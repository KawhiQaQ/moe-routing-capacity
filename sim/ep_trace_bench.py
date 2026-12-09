"""Fixed-global-batch replay of held-out MoE routing, with measured dispatch, SwiGLU and combine.

Weights and activations are deterministic probes at original routed-FFN dimensions.
Routing, admission and placement are frozen outside the clock. No shared/dense layers.
"""
import argparse
import json
import os
import time
from pathlib import Path

import numpy as np
import torch
import torch.distributed as dist
import torch.nn.functional as F


def ffn(x, weights):
    gate, up = (x @ weights[0]).chunk(2, dim=-1)
    return (F.silu(gate) * up) @ weights[1]


def expert_weights(e, width, inner, dev, dtype):
    gen = torch.Generator(device=dev).manual_seed(12300 + e)
    def matrix(a, b):
        return torch.randn((a, b), generator=gen, device=dev, dtype=torch.float32).mul_(a**-.5).to(dtype)
    return matrix(width, 2*inner), matrix(inner, width)


class Exchange:
    def __init__(self, encoded, capped, x):
        world, rank = dist.get_world_size(), dist.get_rank()
        b, self.k = encoded.shape
        self.x = x
        self.local_only = world == 1
        self.per_source, self.width = x.shape
        dev = x.device
        lanes = (encoded & 127).reshape(world, -1)
        keep = ((encoded < 128) if capped else np.ones_like(encoded, dtype=bool)).reshape(world,-1)
        target = lanes % world
        counts = np.stack([np.bincount(row[ok], minlength=world) for row, ok in zip(target, keep)])
        self.send, self.recv = counts[rank].tolist(), counts[:,rank].tolist()
        local = np.flatnonzero(keep[rank])
        local = local[np.argsort(target[rank,local], kind="stable")]
        received = lanes[(target == rank) & keep]
        assert len(received) == sum(self.recv)
        perm = np.argsort(received, kind="stable")
        self.groups = np.bincount(received//world, minlength=80//world).tolist()
        def indices(v):
            return torch.as_tensor(np.asarray(v,dtype=np.int64), device=dev)
        self.order, self.inverse = indices(perm), indices(np.argsort(perm))
        self.slots, self.tokens = indices(local), indices(local // self.k)
        self.local_routes = encoded.reshape(world,self.per_source,self.k)[rank]
        self.capped = capped
        self.arrived = x.new_empty((sum(self.recv), self.width))
        self.returned = x.new_empty((sum(self.send), self.width))
        used = np.bincount(lanes[keep], minlength=80)
        offered = np.bincount(lanes.ravel(), minlength=80)
        self.stats = dict(demand_peak_rank=int(offered.reshape(-1,world).sum(0).max()),
                          demand_peak_copy=int(offered.max()), serviced_rank=counts.sum(0).tolist(),
                          offered_rank=offered.reshape(-1,world).sum(0).tolist(),
                          overflow=int((encoded>=128).sum()), served=int(used.sum()), offered=b*self.k,
                          peak_served_copy=int(used.max()), two_way_remote_bytes=int(
                              2*(counts.sum()-counts.trace())*self.width*x.element_size()))

    def run(self, weights, mark=None):
        packed = self.x.index_select(0,self.tokens)
        if self.local_only:
            arrived = packed
        else:
            dist.all_to_all_single(self.arrived,packed,self.recv,self.send)
            arrived = self.arrived
        if mark: mark()
        inputs = arrived.index_select(0,self.order).split(self.groups)
        parts = [ffn(v, w) for v, w in zip(inputs,weights) if len(v)]
        computed = torch.cat(parts).index_select(0,self.inverse) if parts else arrived
        if mark: mark()
        if self.local_only:
            returned = computed
        else:
            dist.all_to_all_single(self.returned,computed,self.send,self.recv)
            returned = self.returned
        slots = self.x.new_zeros((self.per_source*self.k,self.width))
        slots.index_copy_(0,self.slots,returned)
        result = slots.view(self.per_source,self.k,self.width).mean(dim=1)
        if mark: mark()
        return result

    def check(self, owners, inner, dtype, actual):
        # Independently evaluate source tokens from each logical expert's seed,
        # without using either communication permutation or the destination weights.
        ids = np.unique(np.linspace(0, self.per_source-1, min(8,self.per_source), dtype=int))
        local = self.local_routes[ids]
        mask = (local < 128) if self.capped else np.ones_like(local, dtype=bool)
        experts = owners[local & 127]
        expected = self.x.new_zeros((len(ids),self.k,self.width))
        for e in np.unique(experts[mask]):
            row, slot = np.where((experts == e) & mask)
            ix = torch.as_tensor(ids[row], device=self.x.device)
            ws = expert_weights(int(e), self.width, inner, self.x.device, dtype)
            expected[torch.as_tensor(row,device=ix.device),torch.as_tensor(slot,device=ix.device)] = ffn(
                self.x.index_select(0,ix), ws)
        torch.testing.assert_close(actual[torch.as_tensor(ids,device=self.x.device)], expected.mean(1),
                                   atol=.02 if dtype==torch.bfloat16 else 1e-5,
                                   rtol=.03 if dtype==torch.bfloat16 else 1e-4)


def run(args):
    rank = dist.get_rank()
    gpu = args.device == "cuda"
    dev = torch.device("cuda",int(os.environ["LOCAL_RANK"])) if gpu else torch.device("cpu")
    dtype = torch.bfloat16 if gpu else torch.float32
    sync = torch.cuda.synchronize if gpu else lambda: None
    world = dist.get_world_size()
    if world not in (1, 2, 4):
        raise ValueError("The frozen 80-replica layout supports 1, 2 or 4 ranks.")
    with np.load(args.plan,allow_pickle=False) as f:
        plans,owners,policies = f["plans"],f["owners"],f["policies"].tolist()
    layers, windows, _, b, k = plans.shape
    width, inner = (2048,1024 if k==8 else 1408) if gpu else (32,24)
    n_layers = min(layers,args.layers or layers)
    n_windows = min(windows,args.windows or windows)
    repeats = args.repeats or int(np.ceil(1000/(n_layers*n_windows)))
    args.out.mkdir(parents=True,exist_ok=True)
    config = dict(model=args.plan.stem,backend=dist.get_backend(),width=width,inner=inner,
                  device=args.device,dtype=str(dtype),policies=policies,world=world,batch=b,top_k=k,
                  layers=n_layers,windows=n_windows,repeats=repeats,warmup=args.warmup,
                  torch=str(torch.__version__),cuda=torch.version.cuda,hardware=torch.cuda.get_device_name(dev) if gpu else "CPU")
    if world < 4:
        config["visible_devices"] = os.environ.get("CUDA_VISIBLE_DEVICES", "")
        config["shard_order"] = "contiguous original four-source shards"
    if rank==0: print(config,flush=True)
    for layer in range(n_layers):
        file = args.out/f"layer-{layer:02d}.json"
        if file.exists():
            prev=json.loads(file.read_text())
            if prev["config"]!=config: raise ValueError(f"Incompatible checkpoint: {file}")
            continue
        # Reconstruct the exact original four source chunks at every world size.
        shards_per_rank = 4 // world
        chunks = []
        for source in range(rank*shards_per_rank, (rank+1)*shards_per_rank):
            gen = torch.Generator(device=dev).manual_seed(20261209+source+4*layer)
            chunks.append(torch.randn((b//4,width), generator=gen, device=dev, dtype=dtype))
        x = chunks[0] if len(chunks)==1 else torch.cat(chunks)
        weights=[[expert_weights(int(e),width,inner,dev,dtype) for e in a[rank::world]]
                 for a in owners[layer]]
        records=[]
        for window in range(n_windows):
            jobs=[]
            for policy in range(len(policies)):
                for capped in (False,True):
                    jobs.append(Exchange(plans[layer,window,policy],capped,x))
            rng=np.random.default_rng(20261209+b+31*layer+window)
            blocks=[dict(window=window,policy=policies[i//2],capped=bool(i%2),**job.stats,
                         slowest_rank_ms=[]) for i,job in enumerate(jobs)]
            if window==0:
                for i in rng.permutation(len(jobs)):
                    job=jobs[i]; layout=(i//2)%2
                    out=job.run(weights[layout]); sync()
                    job.check(owners[layer,layout],inner,dtype,out)
                    for _ in range(args.warmup): job.run(weights[layout])
            for cycle in range(repeats+1):
                for i in rng.permutation(len(jobs)):
                    job=jobs[i]; layout=(i//2)%2
                    sync(); dist.barrier(); sync()
                    if cycle==repeats:
                        stamps=[]
                        def stamp():
                            if gpu:
                                evt=torch.cuda.Event(enable_timing=True); evt.record(); stamps.append(evt)
                            else:
                                stamps.append(time.perf_counter_ns())
                        stamp()
                        job.run(weights[layout],stamp); sync()
                        values=[a.elapsed_time(c) if gpu else (c-a)/1e6 for a,c in zip(stamps,stamps[1:])]
                    else:
                        start=time.perf_counter_ns()
                        job.run(weights[layout]); sync()
                        values=[(time.perf_counter_ns()-start)/1e6]
                    elapsed=torch.tensor(values,device=dev,dtype=torch.float64)
                    dist.all_reduce(elapsed,op=dist.ReduceOp.MAX)
                    if rank==0:
                        if cycle==repeats: blocks[i]["dispatch_ffn_combine_ms"]=elapsed.tolist()
                        else: blocks[i]["slowest_rank_ms"].append(elapsed.item())
            records.extend(blocks)
        if rank==0:
            tmp=file.with_suffix(".tmp")
            tmp.write_text(json.dumps(dict(layer=layer,config=config,records=records))+"\n")
            tmp.replace(file)
            print(args.plan.stem,layer+1,"/",n_layers,flush=True)
        dist.barrier()


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--device",choices=["cpu","cuda"],default="cuda")
    parser.add_argument("--layers",type=int)
    parser.add_argument("--windows",type=int)
    parser.add_argument("--repeats",type=int)
    parser.add_argument("--warmup",type=int,default=3)
    args=parser.parse_args()
    torch.set_num_threads(1)
    if args.device=="cuda": torch.cuda.set_device(int(os.environ["LOCAL_RANK"]))
    dist.init_process_group("nccl" if args.device=="cuda" else "gloo")
    try:
        with torch.inference_mode(): run(args)
    finally:
        dist.destroy_process_group()
