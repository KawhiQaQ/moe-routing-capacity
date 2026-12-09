"""Repeat the four R=16 quality endpoints using the original FP16 V100 protocol."""
import argparse
import json
from pathlib import Path
from types import MethodType

import numpy as np
import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM

from olmoe_capped import dispatch
from olmoe_forward import evaluate


@torch.inference_mode()
def run(model_path, input_dir, output):
    output.mkdir(parents=True, exist_ok=True)
    model = AutoModelForCausalLM.from_pretrained(
        model_path, torch_dtype=torch.float16, device_map={"": 0},
        attn_implementation="eager", local_files_only=True,
    ).eval()
    ids = torch.from_numpy(np.load(input_dir / "requests.npy")).long()
    layout = np.load(input_dir / "frozen-layout.npy")
    assert ids.shape == (512, 256) and layout.shape == (16, 64)
    assert (layout.sum(1) == 80).all()
    modules = [layer.mlp for layer in model.model.layers]
    for w in range(192, 256):
        path = output / f"window-{w}.json"
        if path.exists():
            continue
        x = ids[2*w:2*w+2].cuda()
        native = evaluate(model, x, w, None)
        rows = []
        for cap, eta in ((None, 0.), (None, 1.), (80, 0.), (80, 1.)):
            records, originals = [], [m.forward for m in modules]
            try:
                for i, m in enumerate(modules):
                    m.forward = MethodType(dispatch(i, w, eta, layout[i], cap, records), m)
                states = model.model(x, use_cache=False).last_hidden_state
                losses = [F.cross_entropy(model.lm_head(h[:-1]).float(), labels[1:], reduction="sum").item()
                          for h, labels in zip(states, x)]
            finally:
                for m, old in zip(modules, originals):
                    m.forward = old
            assert len(records) == 16 and np.isfinite(losses).all()
            for i, rec in enumerate(records):
                assert sum(rec["offered"]) == 4096
                assert rec["skipped"] == (0 if cap is None else np.maximum(np.array(rec["offered"]) - cap * layout[i], 0).sum())
            if cap is None and eta == 0:
                assert [r["offered"] for r in records] == native["counts"]
                np.testing.assert_allclose(losses, native["nll_sum"], rtol=1e-6, atol=1e-4)
            rows.append(dict(window=w, R=16, cap_per_copy=cap, eta=eta, nll_sum=losses, layers=records))
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(rows, allow_nan=False)+"\n")
        tmp.replace(path)
        if (w+1) % 8 == 0:
            print(w-191, "/64", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("model", "input", "output"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    run(args.model, args.input, args.output)
