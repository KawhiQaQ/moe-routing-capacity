"""Aggregate held-out OLMoE prediction losses and fixed-budget placement effects."""
import json
import hashlib
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"data"/"olmoe64"
ETAS = (0., .25, .5, 2/3, 1.)


def capped_results(draws):
    layout=np.load(DATA/"frozen-layout.npy")
    data={}
    for t in range(64):
        rows=json.loads((DATA/"capped"/f"window-{192+t}.json").read_text())
        assert len(rows)==7
        for row in rows:
            cap,eta=row["cap_per_copy"],row["eta"]
            offered=np.array([layer["offered"] for layer in row["layers"]])
            skipped=np.array([layer["skipped"] for layer in row["layers"]])
            assert offered.shape==(16,64) and (offered.sum(1)==4096).all()
            expected=np.maximum(offered-layout*cap,0).sum(1) if cap else np.zeros(16)
            assert np.array_equal(expected,skipped)
            key=cap,eta
            data.setdefault(key,[]).append([np.mean(row["nll_sum"])/255,skipped.sum()/65536,
                                  ((offered+layout-1)//layout).max(1).mean()/64])
    out=[]
    for (cap,eta),rows in data.items():
        v=np.array(rows)
        base=np.array(data[(cap,0.)])
        delta=v-base
        out.append(dict(cap_per_copy=cap,eta=eta,R=16,nll=float(v[:,0].mean()),ppl=float(np.exp(v[:,0].mean())),
                   actual_skipped=float(v[:,1].mean()),offered_peak_cf=float(v[:,2].mean()),
                   delta_vs_same_cap_eta0=delta.mean(0).tolist(),
                   paired_ci=np.quantile(delta[draws].mean(1),[.025,.975],axis=0).tolist()))
    return out


def main():
    manifest=json.loads((DATA/"requests.json").read_text())["requests"]
    assert len({r["group_sha256"] for r in manifest})==len({r["sha256"] for r in manifest})==512
    assert all(r["split"]==("history" if j<384 else "holdout") for j,r in enumerate(manifest))
    tokens=np.load(DATA/"requests.npy")
    assert all(hashlib.sha256(x.astype("<i4").tobytes()).hexdigest()==r["sha256"] for x,r in zip(tokens,manifest))
    domains=np.array([r["domain"] for r in manifest[384:]]).reshape(64,2)
    native_trace=np.concatenate([np.load(DATA/"traces"/f"group-{i:02d}.npz")["top8"].reshape(16,8,512,8).swapaxes(0,1)
                                 for i in range(24,32)])
    nll=np.empty((64,5,2)); cf=np.empty((64,5)); overflow=np.empty_like(cf); change=np.empty_like(cf)
    trace_error=[]
    for t in range(64):
        records=json.loads((DATA/"quality"/f"window-{t+192}.json").read_text())
        assert [r["eta"] for r in records]==list(ETAS)
        for i,r in enumerate(records):
            counts=np.asarray(r["counts"])
            assert r["window"]==t+192 and counts.shape==(16,64) and np.all(counts.sum(1)==4096)
            nll[t,i]=np.asarray(r["nll_sum"])/255
            cf[t,i]=counts.max(1).mean()/64
            overflow[t,i]=np.maximum(counts-80,0).sum()/(4096*16)
            change[t,i]=np.mean(r["changed"])/512
            if i==0:
                ref=np.array([np.bincount(x.ravel(),minlength=64) for x in native_trace[t]])
                trace_error.append(float(abs(counts-ref).sum()/(2*4096*16)))
    assert np.isfinite(nll).all() and np.all(change[:,0]==0)
    rng=np.random.default_rng(91793)
    sample=rng.integers(64,size=(10000,64))
    def ci(x):
        return np.quantile(x[sample].mean(axis=1),[.025,.975]).tolist()
    detail=[]
    for i,eta in enumerate(ETAS):
        loss=nll[:,i].mean(1); delta=loss-nll[:,0].mean(1)
        domain_results={}
        for d in ("text","code","math"):
            mask=(domains==d)
            diff=((nll[:,i]-nll[:,0])*mask).sum(1)
            estimates=diff[sample].sum(1)/mask.sum(1)[sample].sum(1)
            domain_results[d]=dict(requests=int(mask.sum()),nll=float(nll[:,i][mask].mean()),
                 delta=float(diff.sum()/mask.sum()),delta_ci=np.quantile(estimates,[.025,.975]).tolist())
        detail.append(dict(eta=eta,nll=float(loss.mean()),ppl=float(np.exp(loss.mean())),
             delta_nll=float(delta.mean()),delta_nll_ci=ci(delta),peak_cf=float(cf[:,i].mean()),
             delta_peak_ci=ci(cf[:,i]-cf[:,0]),projected_overflow=float(overflow[:,i].mean()),
             delta_overflow_ci=ci(overflow[:,i]-overflow[:,0]),changed_fraction=float(change[:,i].mean()),
             domains=domain_results))
    replay=json.loads((DATA/"replay.json").read_text())
    configs=[r for r in replay["replay"] if r["R"]==16 and r["cf"]==1.25]
    effects=[]
    for b in (512,1024,2048,4096):
        g={r["policy"]:np.array(r["window_means"]) for r in configs if r["B"]==b}
        nt=len(g["fixed_id"])
        ix=rng.integers(nt,size=(10000,nt))
        for method,baseline in (("history_drop","history_split"),("history_drop","fixed_id"),
                                ("history_drop+p2c","history_drop")):
            d=g[method]-g[baseline]
            effects.append(dict(B=b,method=method,baseline=baseline,delta=d.mean(0).tolist(),
                                paired_ci=np.quantile(d[ix].mean(1),[.025,.975],axis=0).tolist()))
    for point in detail:
        point["on_nll_peak_frontier"]=not any(q["nll"]<=point["nll"] and q["peak_cf"]<=point["peak_cf"]
                    and (q["nll"]<point["nll"] or q["peak_cf"]<point["peak_cf"]) for q in detail)
    capped=capped_results(sample)
    (DATA/"summary.json").write_text(json.dumps(dict(quality=detail,capped=capped,replay_effects=effects,
         native_count_total_variation_B512_vs_B4096=float(np.mean(trace_error)),quality_targets=128*255),
         indent=2,allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
