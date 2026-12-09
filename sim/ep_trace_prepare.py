"""Export frozen four-rank replay plans and check them against the original held-out study."""
import argparse
import json
from pathlib import Path

import numpy as np

from olmoe_replay import fit

POLICIES = ("history_split", "history_drop", "history_split+p2c", "history_drop+p2c")
BATCHES = (512, 1024, 2048, 4096)
ROOT = Path(__file__).resolve().parents[1]


def trace_layers(directory):
    files = sorted((directory / "traces").glob("*.npz"))
    if directory.name == "deepseek64":
        assert len(files) == 27
        for path in files:
            with np.load(path) as record:
                yield record["top6"].reshape(-1, 6), record["backup"].ravel()
    else:
        assert len(files) == 32
        top, backup = [], []
        for path in files:
            with np.load(path) as record:
                top.append(record["top8"])
                backup.append(record["ninth"])
        yield from zip(np.concatenate(top, axis=1), np.concatenate(backup, axis=1))


def place(copies):
    # The base expert e always lives on rank e % 4. Equal memory per rank.
    # Extra copies prefer distinct ranks, then the least occupied rank.
    owners = np.full(80, -1, dtype=np.int16)
    owners[:64] = np.arange(64)
    occupancy = np.zeros(4, dtype=int)
    slots = [[e] for e in range(64)]
    for e in range(64):
        for _ in range(int(copies[e]) - 1):
            used = {slot % 4 for slot in slots[e]}
            rank = min((i for i in range(4) if occupancy[i] < 4),
                       key=lambda i: (i in used, occupancy[i], (i-e)%4))
            slot = 64 + 4 * occupancy[rank] + rank
            slots[e].append(slot)
            owners[slot] = e
            occupancy[rank] += 1
    assert np.all(occupancy == 4) and np.array_equal(np.bincount(owners), copies)
    return owners, slots


def plan_window(top, backup, slots, cap, dual):
    counts = [0] * 64
    copies = list(map(len, slots))
    encoded = bytearray()
    # Round-robin assignment within an expert. Bit 7 means beyond its local cap.
    for row, alt in zip(top.tolist(), backup.tolist()):
        for position, original in enumerate(row):
            e = original
            if dual and position == len(row)-1 and counts[alt]*copies[e] < counts[e]*copies[alt]:
                e = alt
            n = counts[e]
            encoded.append(slots[e][n % copies[e]] + (128 if n >= cap*copies[e] else 0))
            counts[e] = n + 1
    return np.frombuffer(encoded, dtype=np.uint8).reshape(top.shape)


def prepare(model, out):
    directory = ROOT / "data" / model
    replay = json.loads((directory / "replay.json").read_text())["replay"]
    reference = {(r["B"], r["policy"]): r for r in replay if r["cf"] == 1.25 and r["R"] == 16}
    k, layers = (8, 16) if model == "olmoe64" else (6, 27)
    traces = list(trace_layers(directory))
    assert len(traces) == layers
    for b in BATCHES:
        windows = 64*512//b
        cap = int(1.25*b*k/64)
        plans = np.empty((layers, windows, len(POLICIES), b, k), dtype=np.uint8)
        owners = np.empty((layers, 2, 80), dtype=np.uint8)
        for layer, (top, alt) in enumerate(traces):
            hist = top[:192*512].reshape(-1, b, k)
            counts = np.stack([np.bincount(x.ravel(), minlength=64) for x in hist])
            layouts = fit(counts, cap, 16)
            test = top[192*512:].reshape(windows, b, k)
            backups = alt[192*512:].reshape(windows, b)
            for layout_id, name in enumerate(POLICIES[:2]):
                owners[layer, layout_id], slots = place(layouts[name])
                for window, (x, y) in enumerate(zip(test, backups)):
                    for dual in (False, True):
                        policy = layout_id + 2 * int(dual)
                        plans[layer, window, policy] = plan_window(x, y, slots, cap, dual)
        rates = (plans >= 128).mean(axis=(0,3,4))
        for policy, name in enumerate(POLICIES):
            if (b, name) in reference:
                target = np.array(reference[b, name]["window_means"])[:,0]
                np.testing.assert_allclose(rates[:,policy], target, rtol=0, atol=1e-12)
        dest = out / f"{model}-b{b}.npz"
        np.savez_compressed(dest, plans=plans, owners=owners, policies=np.array(POLICIES), cap=cap)
        print(model, b, 'verified', rates.mean(0), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for model_name in ("olmoe64", "deepseek64"):
        prepare(model_name, args.out)
