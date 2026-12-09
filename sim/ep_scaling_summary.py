"""Compare expert-path strong scaling and policy effects on matched held-out windows."""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from ep_trace_compare import bootstrap_p99, check_case
from ep_trace_summary import summarize


MEMBERS = {"single0": (0,), "pair01": (0, 1), "pair02": (0, 2), "four": (0, 1, 2, 3)}
SCALING_PAIRS = (
    ("single0", "pair01"), ("single0", "pair02"), ("single0", "four"),
    ("pair01", "pair02"), ("pair01", "four"), ("pair02", "four"),
)
BASELINE = "history_split"
COMBINED = "history_drop+p2c"


def bounds(values):
    return np.quantile(values, [.025, .975]).tolist()


def verify_environment(root, four, plans):
    environment = (root / "environment.txt").read_text()
    original = (four / "environment.txt").read_text()
    uuids = {}
    for line in environment.splitlines():
        fields = [field.strip() for field in line.split(",")]
        if len(fields) >= 2 and fields[0].isdigit() and fields[1].startswith("GPU-"):
            index, uuid = int(fields[0]), fields[1]
            uuids[index] = uuid
            assert f"GPU {index}: NVIDIA GeForce RTX 3090 (UUID: {uuid})" in original
    assert set(uuids) == {0, 1, 2, 3} and len(set(uuids.values())) == 4
    for plan in plans:
        digest = hashlib.sha256(plan.read_bytes()).hexdigest()
        assert digest in environment and digest in original, plan.name
    return uuids


def sampled_latencies(folder, name, plan, model, uuids, routes, policies, draws):
    layers, windows = routes.shape[:2]
    world = len(MEMBERS[name])
    times = {(p, c): [[] for _ in range(windows)] for p in policies for c in (False, True)}
    policy_indices = {policy: i for i, policy in enumerate(policies)}
    for layer in range(layers):
        path = folder / plan.stem / f"layer-{layer:02d}.json"
        data = json.loads(path.read_text())
        cfg = data["config"]
        expected_inner = 1024 if model == "olmoe64" else 1408
        assert (cfg["width"], cfg["inner"], cfg["dtype"]) == (2048, expected_inner, "torch.bfloat16")
        if name != "four":
            assert cfg["visible_devices"].split(",") == [uuids[g] for g in MEMBERS[name]]
        for record in data["records"]:
            policy, capped, window = record["policy"], record["capped"], record["window"]
            check_case(record, routes[layer, window, policy_indices[policy]], cfg["width"], world)
            times[policy, capped][window].extend(record["slowest_rank_ms"])
    return {key: bootstrap_p99(np.asarray(values), draws) for key, values in times.items()}


def run(root, four, plans):
    plans = sorted(plans.glob("*-b*.npz"))
    assert len(plans) == 8
    uuids = verify_environment(root, four, plans)
    folders = {name: (four if name == "four" else root / name) for name in MEMBERS}
    metrics = []
    for name, members in MEMBERS.items():
        for row in summarize(folders[name], len(members)):
            metrics.append(dict(configuration=name, gpus=list(members), **row))
    lookup = {(r["configuration"], r["model"], r["B"], r["policy"], r["capped"]): r for r in metrics}
    original = json.loads((four / "summary.json").read_text())
    assert len(original) == 64
    for row in original:
        current = lookup["four", row["model"], row["B"], row["policy"], row["capped"]]
        for key in ("p50_ms", "p99_ms", "overflow_fraction", "mean_remote_bytes"):
            assert np.isclose(current[key], row[key], rtol=1e-12, atol=1e-12)

    scaling, effects = [], []
    for plan in plans:
        model, size = plan.stem.rsplit("-b", 1)
        batch = int(size)
        with np.load(plan, allow_pickle=False) as archive:
            routes, policies = archive["plans"], archive["policies"].tolist()
        windows = routes.shape[1]
        draws = np.random.default_rng(20261209 + batch).integers(windows, size=(4000, windows))
        sampled = {
            name: sampled_latencies(folder, name, plan, model, uuids, routes, policies, draws)
            for name, folder in folders.items()
        }
        for capped in (False, True):
            for policy in policies:
                group = {name: lookup[name, model, batch, policy, capped] for name in MEMBERS}
                assert all(row["overflow_fraction"] == group["four"]["overflow_fraction"]
                           for row in group.values())
                assert group["single0"]["mean_remote_bytes"] == 0
                for key in ("mean_remote_bytes", "demand_peak_rank_mean", "served_peak_rank_mean"):
                    assert group["pair01"][key] == group["pair02"][key]
                for base, other in SCALING_PAIRS:
                    left, right = group[base], group[other]
                    sx, sy = sampled[base][policy, capped], sampled[other][policy, capped]
                    scaling.append(dict(
                        model=model, B=batch, capped=capped, policy=policy, base=base, other=other,
                        p50_speedup=left["p50_ms"] / right["p50_ms"],
                        p99_speedup=left["p99_ms"] / right["p99_ms"],
                        p99_speedup_window_range95=bounds(sx / sy),
                        p99_delta_ms=right["p99_ms"] - left["p99_ms"],
                        p99_delta_ms_window_range95=bounds(sy - sx),
                    ))
            for name in MEMBERS:
                base, other = (lookup[name, model, batch, p, capped] for p in (BASELINE, COMBINED))
                diff = sampled[name][COMBINED, capped] - sampled[name][BASELINE, capped]
                effects.append(dict(
                    configuration=name, model=model, B=batch, capped=capped,
                    p99_delta_ms=other["p99_ms"] - base["p99_ms"],
                    p99_delta_pct=(other["p99_ms"] / base["p99_ms"] - 1) * 100,
                    paired_window_range95_ms=bounds(diff),
                ))
    assert (len(metrics), len(scaling), len(effects)) == (256, 384, 64)
    for name, rows in (("summary", metrics), ("strong-scaling", scaling), ("policy-effects", effects)):
        (root / (name + ".json")).write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("root", "four", "plans"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    run(args.root, args.four, args.plans)
