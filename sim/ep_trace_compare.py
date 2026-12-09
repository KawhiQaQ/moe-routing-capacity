"""Audit recorded expert-parallel workloads and compare paired policies on the same held-out windows."""
import argparse
import json
from pathlib import Path

import numpy as np

from ep_trace_summary import summarize


COMPARISONS = [
    ("combined", "history_split", "history_drop+p2c"),
    ("allocation_native", "history_split", "history_drop"),
    ("allocation_p2c", "history_split+p2c", "history_drop+p2c"),
    ("routing_split", "history_split", "history_split+p2c"),
    ("routing_marginal", "history_drop", "history_drop+p2c"),
]


def check_case(record, encoded, width, world=4):
    mask = encoded < 128
    lanes = encoded & 127
    selected = mask if record["capped"] else np.ones_like(mask)
    src = np.broadcast_to(np.arange(world).repeat(len(encoded)//world)[:, None], encoded.shape)
    dest = lanes % world
    offered = np.bincount(lanes.ravel(), minlength=80)
    served = np.bincount(lanes[selected], minlength=80)
    assert record["offered_rank"] == offered.reshape(-1, world).sum(0).tolist()
    assert record["serviced_rank"] == served.reshape(-1, world).sum(0).tolist()
    assert record["demand_peak_copy"] == offered.max() and record["peak_served_copy"] == served.max()
    assert record["two_way_remote_bytes"] == 2 * width * 2 * np.count_nonzero((src != dest) & selected)
    assert record["overflow"] == np.count_nonzero(~mask)


def bootstrap_p99(samples, draws):
    # samples[window] includes all matching layers and timing repetitions.
    out = []
    for block in np.array_split(draws, max(1, len(draws)//64)):
        times = samples[block].reshape(len(block), -1)
        out.extend(np.quantile(times, .99, axis=1))
    return np.array(out)


def main(root, plans, world=4):
    summaries = summarize(root, world)
    lookup = {(r["model"], r["B"], r["policy"], r["capped"]): r for r in summaries}
    rows = []
    for plan in sorted(plans.glob("*-b*.npz")):
        model, b_text = plan.stem.rsplit("-b", 1)
        b = int(b_text)
        with np.load(plan, allow_pickle=False) as f:
            arr, names = f["plans"], f["policies"].tolist()
        layers, windows = arr.shape[:2]
        rng = np.random.default_rng(20261209 + b)
        draws = rng.integers(windows, size=(4000, windows))
        stats = {(p, c): [[] for _ in range(windows)] for p in names for c in (False, True)}
        for layer in range(layers):
            path = root / plan.stem / f"layer-{layer:02d}.json"
            result = json.loads(path.read_text())
            for r in result["records"]:
                pol, cap, win = r["policy"], r["capped"], r["window"]
                check_case(r, arr[layer, win, names.index(pol)], result["config"]["width"], world)
                stats[pol, cap][win].extend(r["slowest_rank_ms"])
        for cap in (False, True):
            sampled = {p: bootstrap_p99(np.asarray(stats[p, cap]), draws) for p in names}
            for contrast, left, right in COMPARISONS:
                base, test = (lookup[model, b, p, cap] for p in (left, right))
                delta = sampled[right] - sampled[left]
                ci = np.quantile(delta, [.025, .975]).tolist()
                rows.append(dict(model=model, batch=b, capped=cap, contrast=contrast,
                                 baseline=left, alternative=right, windows=windows,
                                 p99_delta_ms=test["p99_ms"]-base["p99_ms"],
                                 p99_delta_pct=100*(test["p99_ms"]/base["p99_ms"]-1),
                                 p99_delta_ms_paired_window_percentile95=ci,
                                 overflow_reduction_pp=100*(base["overflow_fraction"]-test["overflow_fraction"]),
                                 served_peak_rank_delta=test["served_peak_rank_mean"]-base["served_peak_rank_mean"]))
    assert len(rows) == 80
    (root/"paired-comparisons.json").write_text(json.dumps(rows,indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("plans", type=Path)
    parser.add_argument("--world", type=int, choices=(1,2,4), default=4)
    args = parser.parse_args()
    main(args.root, args.plans, args.world)
