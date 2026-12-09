"""DeepSeekMoE-16B native traces and paired capacity interventions on one GPU."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM
from transformers.modeling_attn_mask_utils import _prepare_4d_causal_attention_mask

ETAS = (0., .25, .5, 2/3, 1.)
N_MOE = 27
PACK = 4  # independent 512-token capacity windows per physical forward


def gate_values(gate, hidden, native, weights):
    logits = F.linear(hidden.flatten(0,1), gate.weight)
    scores = logits.softmax(-1)
    assert not gate.norm_topk_prob
    order = weights.argsort(dim=-1, descending=True, stable=True)
    ranked = native.gather(1, order)
    alt = scores.scatter(1, native, -1).argmax(-1)
    return logits, scores, order, ranked, alt


def plan(ranked, backup, copies, cap, eta, layer, first_window):
    """Keep first five experts and choose between the least-weight native slot and its backup."""
    n = len(ranked)
    assert n%512==0 and (copies>0).all()
    choose = np.zeros(n, dtype=bool)
    keep = np.ones((n,6), dtype=bool)
    records = []
    copies = copies.tolist()
    ranks = ranked.tolist()
    alts = backup.tolist()
    for group in range(n//512):
        window = first_window+group
        enabled = np.random.default_rng(20261208+window*N_MOE+layer-1).random(512)<eta
        counts = [0]*64
        for i in range(512):
            t = 512*group+i
            for slot, e in enumerate(ranks[t]):
                if slot==5 and enabled[i]:
                    alt=alts[t]
                    if counts[alt]*copies[e] < counts[e]*copies[alt]:
                        choose[t]=True
                        e=alt
                counts[e]+=1
                if cap is not None and counts[e]>cap*copies[e]:
                    keep[t,slot]=False
        area = slice(group*512,(group+1)*512)
        skipped=int((~keep[area]).sum())
        assert sum(counts)==3072
        assert skipped==(0 if cap is None else sum(max(0,c-cap*m) for c,m in zip(counts,copies)))
        records.append(dict(offered=counts,skipped=skipped,changed=int(choose[area].sum())))
    return choose,keep,records


@contextmanager
def intervene(moe, copies, cap, eta, layer, first_window, records):
    native_gate=moe.gate.forward
    native_infer=moe.moe_infer
    admitted=None

    def gate(hidden):
        nonlocal admitted
        ix, weights, aux = native_gate(hidden)
        _, scores, order, ranked, alt = gate_values(moe.gate,hidden,ix,weights)
        change, keep, groups = plan(ranked.cpu().numpy(),alt.cpu().numpy(),copies,cap,eta,layer,first_window)
        records.extend(groups)
        if change.any():
            rows=torch.from_numpy(np.flatnonzero(change)).to(ix.device)
            ix=ix.clone()
            ix[rows,order[rows,-1]]=alt[rows]
            weights=scores.gather(1,ix)
        if not keep.all():
            admitted=torch.empty_like(ix,dtype=torch.bool).scatter_(1,order,torch.from_numpy(keep).to(ix.device)).flatten()
        return ix, weights, aux

    def infer(x, ids, weights):
        if admitted is None:
            return native_infer(x,ids,weights)
        # Match native expert ordering and scatter-reduction, dispatching only accepted calls.
        perm=ids.argsort()
        perm=perm[admitted[perm]]
        sizes=ids[perm].bincount(minlength=64).tolist()
        out=torch.zeros_like(x)
        for expert, slots in zip(moe.experts,perm.split(sizes)):
            if slots.numel():
                rows=slots//6
                y=expert(x[rows])
                y.mul_(weights[slots])
                out.scatter_reduce_(0,rows[:,None].expand_as(y),y,reduce="sum")
        return out
    moe.gate.forward=gate
    moe.moe_infer=infer
    try:
        yield
    finally:
        moe.gate.forward=native_gate
        moe.moe_infer=native_infer


class Runner:
    def __init__(self, model_dir, data):
        self.data=data
        self.ids=torch.from_numpy(np.load(data/"requests.npy")).long()
        self.model=AutoModelForCausalLM.from_pretrained(model_dir,torch_dtype=torch.bfloat16,
                    attn_implementation="eager",trust_remote_code=True,local_files_only=True,
                    low_cpu_mem_usage=True).eval()
        cfg=self.model.config
        assert (cfg.num_hidden_layers,cfg.first_k_dense_replace,cfg.num_experts_per_tok,
                cfg.n_routed_experts,cfg.n_shared_experts)==(28,1,6,64,2)
        self.stream=torch.cuda.mem_get_info()[0] < 36*1024**3
        if not self.stream:
            self.model.cuda()
        self.base=self.model.model
        self.base.embed_tokens.cuda()
        self.base.norm.cuda()
        self.model.lm_head.cuda()
        print("layer streaming",self.stream,"free bytes",torch.cuda.mem_get_info()[0], flush=True)

    def blocks(self):
        for i,block in enumerate(self.base.layers):
            if self.stream:
                block.cuda()
            yield i,block
            if self.stream:
                block.cpu()

    def embed(self,ids):
        return self.base.embed_tokens(ids.cuda()).cpu()

    def step(self,block,cpu_states):
        h=cpu_states.cuda()
        n,t=h.shape[:2]
        mask=_prepare_4d_causal_attention_mask(None,(n,t),h,0)
        pos=torch.arange(t,device=h.device)[None]
        return block(h,attention_mask=mask,position_ids=pos,use_cache=False)[0].cpu()

    def losses(self,states,ids):
        values=[]
        for h,x in zip(states.cuda(),ids.cuda()):
            logits=self.model.lm_head(h[:-1]).float()
            values.append(F.cross_entropy(logits,x[1:],reduction="sum").item())
        assert np.isfinite(values).all()
        return values

    def reference(self,ids):
        handles=[]
        if self.stream:
            for b in self.base.layers:
                handles.append(b.register_forward_pre_hook(lambda m,a: (m.cuda(),None)[1]))
                handles.append(b.register_forward_hook(lambda m,a,o: (m.cpu(),None)[1]))
        try:
            result=self.base(ids.cuda(),use_cache=False).last_hidden_state
            return self.losses(result,ids)
        finally:
            for handle in handles:handle.remove()

    def traces(self):
        folder=self.data/"traces"
        folder.mkdir(exist_ok=True)
        groups=list(self.ids.split(16))
        reference=self.reference(groups[0])
        states=[self.embed(ids) for ids in groups]
        for i,block in self.blocks():
            bits=[]; top=[]; backups=[]
            def record(gate,args,out):
                logits,_,_,ranked,alt=gate_values(gate,args[0],out[0],out[1])
                bits.append(logits.view(torch.uint16).cpu().numpy())
                top.append(ranked.byte().cpu().numpy())
                backups.append(alt.byte().cpu().numpy())
            handle=block.mlp.gate.register_forward_hook(record) if i else None
            try:
                for n,h in enumerate(states):
                    states[n]=self.step(block,h)
            finally:
                if handle:handle.remove()
            if i:
                np.savez_compressed(folder/f"layer-{i:02d}.npz",logits_bf16=np.stack(bits),
                        top6=np.stack(top),backup=np.stack(backups))
            print("trace layer",i,flush=True)
        actual=self.losses(self.base.norm(states[0].cuda()),groups[0])
        np.testing.assert_allclose(actual,reference,rtol=0,atol=1e-4)
        (self.data/"trace-check.json").write_text(json.dumps(dict(native_nll_sum=reference,
                 layerwise_nll_sum=actual,streamed=self.stream))+"\n")

    def quality(self):
        layout=np.load(self.data/"frozen-layout.npy")
        assert layout.shape==(27,64) and (layout.sum(1)==80).all()
        configs=[(0,None,e) for e in ETAS]+[(16,None,0.),(16,None,1.)]+[(16,60,e) for e in ETAS]
        groups=list(self.ids[384:].split(2*PACK))
        native_reference=self.reference(groups[0])
        initial=[self.embed(ids) for ids in groups]
        states={conf:list(initial) for conf in configs}
        histories={c:[[] for _ in range(64)] for c in configs}
        for i,b in self.blocks():
            if i==0:
                clean=[self.step(b,h) for h in initial]
                states={conf:list(clean) for conf in configs}
                continue
            for conf in configs:
                budget,cap,eta=conf
                copies=layout[i-1] if budget else np.ones(64,int)
                for j,h in enumerate(states[conf]):
                    rec=[]
                    if conf==(0,None,0.):
                        def record_native(gate,args,out):
                            for group in out[0].cpu().numpy().reshape(PACK,512,6):
                                counts=np.bincount(group.ravel(),minlength=64)
                                rec.append(dict(offered=counts.tolist(),skipped=0,changed=0))
                        with b.mlp.gate.register_forward_hook(record_native):
                            states[conf][j]=self.step(b,h)
                    else:
                        with intervene(b.mlp,copies,cap,eta,i,192+j*PACK,rec):
                            states[conf][j]=self.step(b,h)
                    assert len(rec)==PACK
                    for n,row in enumerate(rec):
                        histories[conf][j*PACK+n].append(row)
            print("quality layer",i,flush=True)
        folder=self.data/"quality"
        folder.mkdir(exist_ok=True)
        rows=[[] for _ in range(64)]
        for c in configs:
            losses=[]
            for h,ids in zip(states[c],groups):
                losses.extend(self.losses(self.base.norm(h.cuda()),ids))
            if c[1] is None and c[2]==0:
                np.testing.assert_allclose(losses[:2*PACK],native_reference,rtol=0,atol=1e-4)
            for n in range(64):
                rows[n].append(dict(window=192+n,R=c[0],cap_per_copy=c[1],eta=c[2],
                        nll_sum=losses[2*n:2*n+2],layers=histories[c][n]))
        for n,row in enumerate(rows):
            (folder/f"window-{192+n}.json").write_text(json.dumps(row,allow_nan=False)+"\n")
        (self.data/"quality-check.json").write_text(json.dumps(dict(native_reference=native_reference,
                  physical_windows_per_forward=PACK,logical_tokens_per_window=512,streamed=self.stream))+"\n")


@torch.inference_mode()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path);p.add_argument("data",type=Path)
    p.add_argument("phase",choices=["trace","quality"])
    args=p.parse_args()
    runner=Runner(args.model,args.data)
    if args.phase=="trace":
        runner.traces()
    else:
        runner.quality()


if __name__=="__main__":
    main()
