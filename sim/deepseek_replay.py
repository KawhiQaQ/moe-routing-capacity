"""Evaluate the frozen placement policies on the DeepSeek native routing traces."""
import argparse
import json
from pathlib import Path

import numpy as np
from olmoe_replay import fit, heterogeneity, measures, reroute, reversal


def run(data):
    top, backup, layer_counts = [], [], []
    for i in range(1, 28):
        with np.load(data / "traces" / f"layer-{i:02d}.npz") as arc:
            t = arc["top6"].reshape(256, 512, 6)
            alt = arc["backup"].reshape(256, 512)
            bits = arc["logits_bf16"].reshape(256, 512, 64)
            scores = (bits.astype(np.uint32)<<16).view(np.float32)
            assert np.isfinite(scores).all()
            assert (np.diff(np.sort(t, axis=-1).astype(int),axis=-1) > 0).all()
            assert not (t==alt[:,:,None]).any() and t.max()<64 and alt.max()<64
        top.append(t); backup.append(alt)
        layer_counts.append(np.stack([np.bincount(w.ravel(), minlength=64) for w in t]))
    counts = np.stack(layer_counts, axis=1)
    np.save(data / "frozen-layout.npy",
            np.stack([fit(counts[:192,l],60,16)["history_drop"] for l in range(27)]))
    assert counts.shape == (256,27,64) and (counts.sum(-1)==3072).all()
    rows = []
    for b in (512,1024,2048,4096):
        group, unit = b//512, b*6//64
        grouped = counts.reshape(-1,group,27,64).sum(1)
        train, test = grouped[:192//group],grouped[192//group:]
        for cf in (.75,1.,1.25):
            cap = int(np.floor(cf*unit))
            for r in (0,8,16,32,64):
                labels = ["fixed_id","history_split","history_drop"]
                if r==16 and cf==1.25:
                    labels.append("history_drop+p2c")
                output = {p:np.empty((len(test),27,2)) for p in labels}
                for l in range(27):
                    layouts = fit(train[:,l],cap,r)
                    for p in labels:
                        m=layouts[p.split("+")[0]]
                        assert len(m)==64 and m.sum()==64+r and m.min()>=1
                        for j,c in enumerate(test[:,l]):
                            if "+" in p:
                                ix=slice(192+j*group,192+(j+1)*group)
                                c=reroute(top[l][ix].reshape(b,6),backup[l][ix].reshape(b),m)
                            output[p][j,l]=measures(c,m,cap,unit)
                for p,v in output.items():
                    windows=v.mean(1)
                    rows.append(dict(B=b,R=r,cf=cf,policy=p,windows=len(test),
                                     drop=float(windows[:,0].mean()),peak_cf=float(windows[:,1].mean()),
                                     window_means=windows.tolist()))
    result=dict(replay=rows,heterogeneity=heterogeneity(counts),reversal=reversal(counts,unit=48))
    (data/"replay.json").write_text(json.dumps(result,allow_nan=False)+"\n")
    print("replay configurations",len(rows),"eligible pairs",result["reversal"]["eligible_pairs"],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path)
    run(parser.parse_args().data)
