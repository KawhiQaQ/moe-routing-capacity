"""Full OLMoE forward with causal dispatch, same-weight copy capacities and slot rejection."""
import argparse
import json
from pathlib import Path
from types import MethodType

import numpy as np
import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM

from olmoe_forward import ranked


def dispatch(layer, window, eta, layout, cap, records):
    def forward(module, hidden_states):
        x = hidden_states.flatten(0,1)
        logits = module.gate(x)
        prob, native, backup = ranked(logits)
        choices = native.cpu().numpy()
        backups = backup.cpu().tolist()
        enabled = np.random.default_rng(20261208+window*16+layer).random(len(choices)) < eta
        keep = np.ones(choices.shape, dtype=bool)
        copies = layout.tolist()
        count = [0]*64
        swaps = 0
        for t, experts in enumerate(choices.tolist()):
            for slot, e in enumerate(experts):
                if slot == 7 and enabled[t]:
                    alt = backups[t]
                    if count[alt]*copies[e] < count[e]*copies[alt]:
                        choices[t,slot] = e = alt
                        swaps += 1
                count[e] += 1
                if cap is not None and count[e] > cap*copies[e]:
                    keep[t,slot] = False
        records.append(dict(offered=count, skipped=int((~keep).sum()),changed=swaps))
        ix = torch.as_tensor(choices,device=x.device)
        admitted = torch.as_tensor(keep,device=x.device)
        weights = prob.gather(1,ix).to(x.dtype)
        output = torch.zeros_like(x)
        expert_mask = F.one_hot(ix,num_classes=64).bool() & admitted.unsqueeze(-1)
        for e, expert in enumerate(module.experts):
            slot,tok = torch.where(expert_mask[:,:,e].T)
            if tok.numel():
                output.index_add_(0,tok,expert(x.index_select(0,tok))*weights[tok,slot,None])
        return output.reshape_as(hidden_states), logits
    return forward


@torch.inference_mode()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("data",type=Path)
    a=p.parse_args()
    layout=np.load(a.data/"frozen-layout.npy")
    assert layout.shape==(16,64) and (layout>=1).all() and (layout.sum(1)==80).all()
    ids=torch.from_numpy(np.load(a.data/"requests.npy")).long()
    model=AutoModelForCausalLM.from_pretrained(a.model,local_files_only=True,device_map={"":0},
                                              torch_dtype=torch.float16,attn_implementation="eager").eval()
    assert not model.config.norm_topk_prob
    folder=a.data/"capped"
    folder.mkdir(exist_ok=True)
    for window in range(192,256):
        path=folder/f"window-{window}.json"
        if path.exists():
            continue
        x=ids[2*window:2*window+2].cuda()
        rows=[]
        for cap,eta in [(None,0.),(None,1.)]+[(80,e) for e in (0.,.25,.5,2/3,1.)]:
            records=[]
            for i,layer in enumerate(model.model.layers):
                layer.mlp.forward=MethodType(dispatch(i,window,eta,layout[i],cap,records),layer.mlp)
            hidden=model.model(x,use_cache=False).last_hidden_state
            losses=[F.cross_entropy(model.lm_head(states[:-1]).float(),labels[1:],reduction="sum").item()
                    for states,labels in zip(hidden,x)]
            assert np.isfinite(losses).all() and all(sum(r["offered"])==4096 for r in records)
            if cap is None and eta==0.:
                native=json.loads((a.data/"quality"/f"window-{window}.json").read_text())[0]
                assert [r["offered"] for r in records]==native["counts"]
                np.testing.assert_allclose(losses,native["nll_sum"],rtol=1e-6,atol=1e-4)
            for i,row in enumerate(records):
                excess=0 if cap is None else int(np.maximum(np.array(row["offered"])-layout[i]*cap,0).sum())
                assert row["skipped"]==excess
            rows.append(dict(window=window,R=16,cap_per_copy=cap,eta=eta,nll_sum=losses,layers=records))
        tmp=path.with_suffix(".tmp")
        tmp.write_text(json.dumps(rows))
        tmp.replace(path)
        if (window+1)%8==0:print("Capped",window-191,"/64",flush=True)


if __name__=="__main__":
    main()
