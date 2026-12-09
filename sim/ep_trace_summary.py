"""Verify a complete GPU replay, then summarize observed pooled layer-latency samples."""
import argparse
import json
import math
from pathlib import Path

import numpy as np


def summarize(root, world=4):
    rows=[]
    for model, layers, top_k in (("olmoe64",16,8),("deepseek64",27,6)):
        for batch in (512,1024,2048,4096):
            windows=32768//batch
            directory=root/f"{model}-b{batch}"
            samples={}
            for layer in range(layers):
                result=json.loads((directory/f"layer-{layer:02d}.json").read_text())
                cfg=result["config"]
                assert result["layer"]==layer and cfg["layers"]==layers and cfg["windows"]==windows
                assert cfg["backend"]=="nccl" and cfg["device"]=="cuda" and cfg["world"]==world
                assert cfg["batch"]==batch and cfg["top_k"]==top_k and cfg["model"]==directory.name
                assert cfg["repeats"]==math.ceil(1000/(layers*windows))
                assert len(cfg["policies"])==4
                records=result["records"]
                keys={(r["policy"],r["capped"],r["window"]) for r in records}
                assert len(records)==len(keys)==windows*8
                assert keys=={(p,cap,w) for p in cfg["policies"] for cap in (True,False) for w in range(windows)}
                for r in records:
                    assert len(r["slowest_rank_ms"])==cfg["repeats"]
                    assert r["offered"]==batch*top_k and sum(r["offered_rank"])==r["offered"]
                    assert r["served"]==sum(r["serviced_rank"])==r["offered"]-(r["overflow"] if r["capped"] else 0)
                    samples.setdefault((r["policy"],r["capped"]),[]).append(r)
            for (policy,capped),records in samples.items():
                times=np.array([r["slowest_rank_ms"] for r in records]).ravel()
                stages=np.array([r["dispatch_ffn_combine_ms"] for r in records])
                assert np.isfinite(times).all() and np.isfinite(stages).all() and (times>0).all()
                p50,p95,p99=np.percentile(times,[50,95,99])
                rows.append(dict(model=model,B=batch,policy=policy,capped=capped,windows=windows,
                                 layers=layers,measurements=int(times.size),p50_ms=p50,p95_ms=p95,p99_ms=p99,
                                 demand_peak_rank_mean=np.mean([r["demand_peak_rank"] for r in records]),
                                 served_peak_rank_mean=np.mean([max(r["serviced_rank"]) for r in records]),
                                 overflow_fraction=np.mean([r["overflow"]/r["offered"] for r in records]),
                                 mean_remote_bytes=np.mean([r["two_way_remote_bytes"] for r in records]),
                                 stage_p50_ms=dict(zip(("dispatch","ffn","combine"),np.median(stages,axis=0)))))
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    p.add_argument("--world",type=int,choices=(1,2,4),default=4)
    args=p.parse_args()
    rows=summarize(args.root,args.world)
    (args.root/"summary.json").write_text(json.dumps(rows,indent=2)+"\n")
    print("Complete model/batch/policy/cap groups:",len(rows))
