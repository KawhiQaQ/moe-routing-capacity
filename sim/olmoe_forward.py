"""OLMoE native prefill traces and paired full-model rerouting on a single GPU."""
import argparse
import json
from pathlib import Path
from types import MethodType

import numpy as np
import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM


def ranked(logits):
    p = logits.softmax(dim=-1, dtype=torch.float32)
    native = p.topk(8, dim=-1).indices
    ninth = p.clone().scatter_(1, native, -1).argmax(dim=-1)
    return p, native, ninth


def choose(native, ninth, enabled):
    selected = native.copy()
    count = np.zeros(64, dtype=np.int32)
    for i, row in enumerate(selected):
        best, alt = row[-1], ninth[i]
        count[row[:-1]] += 1
        if enabled[i] and count[alt] < count[best]:
            row[-1] = alt
        count[row[-1]] += 1
    return selected


def replacement(layer, window, eta, records):
    def forward(module, hidden_states):
        shape = hidden_states.shape
        x = hidden_states.reshape(-1, shape[-1])
        logits = module.gate(x)
        probabilities, native, ninth = ranked(logits)
        base = native.cpu().numpy()
        mask = np.random.default_rng(20261208 + window * 16 + layer).random(len(base)) < eta
        selected = choose(base, ninth.cpu().numpy(), mask)
        records.append((np.bincount(selected.ravel(), minlength=64), int(np.sum(selected[:, -1] != base[:, -1]))))
        ix = torch.from_numpy(selected).to(x.device)
        weights = probabilities.gather(1, ix).to(x.dtype)
        result = torch.zeros_like(x)
        expert_mask = F.one_hot(ix, num_classes=64).permute(2, 1, 0)
        for e, expert in enumerate(module.experts):
            slot, tok = torch.where(expert_mask[e])
            value = expert(x[None, tok].reshape(-1, shape[-1])) * weights[tok, slot, None]
            result.index_add_(0, tok, value.to(x.dtype))
        return result.reshape(shape), logits
    return forward


def evaluate(model, x, window, eta):
    records, originals = [], []
    try:
        if eta is not None:
            for i, layer in enumerate(model.model.layers):
                moe = layer.mlp
                originals.append((moe, moe.forward))
                moe.forward = MethodType(replacement(i, window, eta, records), moe)
        out = model.model(x, use_cache=False, output_router_logits=eta is None)
        if eta is None:
            for logits in out.router_logits:
                base = ranked(logits)[1].cpu().numpy()
                records.append((np.bincount(base.ravel(), minlength=64), 0))
        nll = []
        for states, ids in zip(out.last_hidden_state, x):
            pred = model.lm_head(states[:-1]).float()
            loss = F.cross_entropy(pred, ids[1:], reduction="sum").item()
            if not np.isfinite(loss):
                raise ValueError("Nonfinite NLL")
            nll.append(loss)
        assert len(records) == 16 and all(count.sum() == x.numel() * 8 for count, _ in records)
        return dict(nll_sum=nll, counts=[c.tolist() for c, _ in records], changed=[n for _, n in records])
    finally:
        for moe, original in originals:
            moe.forward = original


@torch.inference_mode()
def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model", type=Path)
    p.add_argument("data", type=Path)
    a = p.parse_args()
    a.data.mkdir(exist_ok=True, parents=True)
    ids = torch.from_numpy(np.load(a.data / "requests.npy")).long()
    assert ids.shape == (512, 256)
    model = AutoModelForCausalLM.from_pretrained(a.model, torch_dtype=torch.float16, device_map={"": 0},
                                                 local_files_only=True, attn_implementation="eager").eval()
    cfg = model.config
    assert (cfg.num_hidden_layers, cfg.num_experts, cfg.num_experts_per_tok, cfg.norm_topk_prob) == (16,64,8,False)
    print("Model loaded", torch.cuda.memory_allocated(), flush=True)
    test = ids[384:386].cuda()
    native = evaluate(model, test, 192, None)
    zero = evaluate(model, test, 192, 0.)
    assert native["counts"] == zero["counts"] and max(zero["changed"]) == 0
    np.testing.assert_allclose(native["nll_sum"], zero["nll_sum"], rtol=1e-6, atol=1e-4)
    print("Native top-8 counts and NLL reproduced at eta=0", flush=True)
    trace_dir = a.data / "traces"
    trace_dir.mkdir(exist_ok=True)
    for group in range(32):
        path = trace_dir / f"group-{group:02d}.npz"
        if path.exists():
            continue
        x = ids[group*16:(group+1)*16].cuda()
        y = model.model(x, use_cache=False, output_router_logits=True)
        logits, selected, backups = [], [], []
        for scores in y.router_logits:
            if not torch.isfinite(scores).all():
                raise ValueError("Nonfinite gate logits")
            _, primary, backup = ranked(scores)
            logits.append(scores.cpu().numpy())
            selected.append(primary.byte().cpu().numpy())
            backups.append(backup.byte().cpu().numpy())
        tmp = path.with_suffix(".tmp.npz")
        np.savez_compressed(tmp, logits=np.stack(logits), top8=np.stack(selected), ninth=np.stack(backups))
        tmp.replace(path)
        del y
        print("Native group", group+1, "/32, peak allocated MiB", torch.cuda.max_memory_allocated()//2**20, flush=True)
    quality = a.data / "quality"
    quality.mkdir(exist_ok=True)
    for window in range(192, 256):
        path = quality / f"window-{window}.json"
        if path.exists():
            continue
        x = ids[2*window:2*window+2].cuda()
        rows = []
        for eta in (0., .25, .5, 2/3, 1.):
            result = evaluate(model, x, window, eta if eta else None)
            rows.append(dict(window=window, eta=eta, **result))
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(rows))
        tmp.replace(path)
        if (window+1)%8 == 0:
            print("Quality", window-191, "/64", flush=True)
    print("Finished", flush=True)


if __name__ == "__main__":
    main()
