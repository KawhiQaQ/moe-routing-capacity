"""Replay equal-budget placements on the held-out routes used in Supplementary Table S2."""
import csv
from pathlib import Path

import numpy as np

from ep_trace_prepare import BATCHES, trace_layers
from olmoe_replay import fit, reroute


DATA = Path(__file__).resolve().parents[1] / "data"
HISTORY_TOKENS = 192 * 512
HOLDOUT_TOKENS = 64 * 512
EXPERTS = 64
BUDGET = 16
POLICIES = ("fixed_id", "history_split", "p95", "mean_plus_sd", "history_drop")


def split_by_score(score):
    copies = np.ones(EXPERTS, dtype=int)
    for _ in range(BUDGET):
        copies[np.argmax(score / copies)] += 1
    return copies


def replay(model):
    # Count integer overflow first so all policies share exactly the same denominator.
    totals = {b: np.zeros((HOLDOUT_TOKENS // b, len(POLICIES), 2), dtype=np.int64)
              for b in BATCHES}
    layers = 0
    for top, backup in trace_layers(DATA / model):
        layers += 1
        k = top.shape[1]
        assert top.shape[0] == len(backup) == HISTORY_TOKENS + HOLDOUT_TOKENS
        for b in BATCHES:
            cap = 5 * k * b // (4 * EXPERTS)
            historical = top[:HISTORY_TOKENS].reshape(-1, b, k)
            counts = np.stack([np.bincount(w.ravel(), minlength=EXPERTS) for w in historical])
            layouts = fit(counts, cap, BUDGET)
            layouts["p95"] = split_by_score(np.quantile(counts, 0.95, axis=0, method="linear"))
            layouts["mean_plus_sd"] = split_by_score(counts.mean(0) + counts.std(0, ddof=0))
            held = top[HISTORY_TOKENS:].reshape(-1, b, k)
            alternatives = backup[HISTORY_TOKENS:].reshape(-1, b)
            for w, (tokens, alt) in enumerate(zip(held, alternatives)):
                native = np.bincount(tokens.ravel(), minlength=EXPERTS)
                for j, policy in enumerate(POLICIES):
                    copies = layouts[policy]
                    assert copies.min() >= 1 and copies.sum() == EXPERTS + BUDGET
                    dual = reroute(tokens, alt, copies)
                    assert native.sum() == dual.sum() == k * b
                    totals[b][w, j, 0] += np.maximum(native - cap * copies, 0).sum()
                    totals[b][w, j, 1] += np.maximum(dual - cap * copies, 0).sum()
    assert (layers, k) == ((16, 8) if model == "olmoe64" else (27, 6))
    for b, values in totals.items():
        for w, window in enumerate(values):
            for j, policy in enumerate(POLICIES):
                yield (model, b, w, policy, layers * k * b, *window[j])


if __name__ == "__main__":
    rows = [r for model in ("olmoe64", "deepseek64") for r in replay(model)]
    with (DATA / "burst_placement_replay.csv").open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(("model", "batch_tokens", "holdout_window", "placement",
                         "offered_calls", "overflow_native", "overflow_p2c"))
        writer.writerows(rows)
