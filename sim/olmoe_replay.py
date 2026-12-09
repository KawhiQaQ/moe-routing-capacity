"""Frozen-placement replay on OLMoE gate traces; the capacity cap is applied after routing."""
import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr
from scipy.stats import spearmanr


DATA = Path(__file__).resolve().parents[1] / "data" / "olmoe64"


def load_routes():
    groups, backups = [], []
    for i in range(32):
        with np.load(DATA / "traces" / f"group-{i:02d}.npz", allow_pickle=False) as archive:
            scores, top, ninth = (archive[k] for k in ("logits", "top8", "ninth"))
            assert scores.shape == (16,4096,64) and scores.dtype == np.float16 and np.isfinite(scores).all()
            assert top.shape == (16,4096,8) and ninth.shape == (16,4096)
            assert top.max() < 64 and ninth.max() < 64
            assert (np.diff(np.sort(top.astype(int),axis=-1),axis=-1)>0).all()
            assert not (top == ninth[:,:,None]).any()
            selected = np.take_along_axis(scores, top, axis=-1)
            alt = np.take_along_axis(scores, ninth[:,:,None], axis=-1)
            # Softmax in FP32 preserves ordering up to final-bit ties.
            assert (np.diff(selected.astype(float), axis=-1) <= 1e-5).all()
            masked = scores.copy()
            np.put_along_axis(masked, top, -np.inf, axis=-1)
            assert np.allclose(masked.max(-1), alt[:,:,0], rtol=0, atol=1e-5)
            assert (selected[:,:,-1] >= alt[:,:,0] - 1e-5).all()
            groups.append(top.reshape(16,8,512,8).swapaxes(0,1))
            backups.append(ninth.reshape(16,8,512).swapaxes(0,1))
    return np.concatenate(groups), np.concatenate(backups)


def fit(history, cap, budget):
    mean = history.mean(0)
    fixed = np.ones(64, int)
    for i in range(budget):
        fixed[i % 64] += 1
    split, drop = np.ones(64,int), np.ones(64,int)
    for _ in range(budget):
        split[np.argmax(mean / split)] += 1
        gain = np.minimum(np.maximum(history - cap * drop, 0), cap).sum(0)
        best = np.flatnonzero(gain == gain.max())
        drop[best[np.argmax(mean[best] / drop[best])]] += 1
    return {"fixed_id": fixed, "history_split": split, "history_drop": drop}


def measures(count, m, cap, unit):
    return [float(np.maximum(count - cap*m, 0).sum()/count.sum()),
            float(((count+m-1)//m).max()/unit)]


def reroute(top, ninth, copies):
    count = [0]*64
    copies = copies.tolist()
    for ranked, alt in zip(top.tolist(), ninth.tolist()):
        for e in ranked[:-1]:
            count[e] += 1
        e = ranked[-1]
        use_alt = count[alt]*copies[e] < count[e]*copies[alt]
        count[alt if use_alt else e] += 1
    return np.array(count)


def heterogeneity(counts):
    # Intra-window pair covariance of token-level inclusion, normalized by p(1-p).
    def rho(obs):
        n = 512
        p = obs.mean(0)/n
        # Independent windows give an unbiased estimate of squared mean inclusion.
        rates = obs/n
        p2 = (rates.sum(0)**2 - (rates**2).sum(0))/(len(rates)*(len(rates)-1))
        pair = (obs*(obs-1.)).mean(0)/(n*(n-1))
        return (pair-p2)/np.maximum(p*(1-p),1e-10)
    hist, test = counts[:192], counts[192:]
    hr, tr = rho(hist), rho(test)
    rank = [float(spearmanr(a,b).statistic) for a,b in zip(hr,tr)]
    return dict(history_rho=hr.tolist(),holdout_rho=tr.tolist(),
                holdout_quantiles=np.quantile(tr,[.1,.5,.9]).tolist(),layer_rank_correlations=rank)


def reversal(counts, unit=64):
    # Test the sign change on the same within-layer expert pairs across two budgets.
    # Require both quotas to be active and both sigmas to lie in the predicted monotone region.
    pairs = []
    draws = np.random.default_rng(87023).integers(64,size=(2000,64))
    bootstrap_hits = np.zeros(len(draws),int)
    for layer in range(counts.shape[1]):
        hist, test = counts[:192,layer]/unit, counts[192:,layer]/unit
        w = hist.mean(0)
        sigma = np.sqrt(np.log1p(hist.var(0)/np.maximum(w*w,1e-15)))
        gamma = .75
        def quota(z):
            return w/gamma*np.exp(z*sigma - sigma**2/2)
        zs = [brentq(lambda z: np.maximum(1,quota(z)).sum() - 64 - r,-100,100) for r in (8,64)]
        quant = [np.quantile(test,ndtr(z),axis=0)/np.maximum(w,1e-10) for z in zs]
        sample_quantiles = np.quantile(test[draws],ndtr(zs),axis=1)/np.maximum(w,1e-10)
        for i,j in zip(*np.triu_indices(64,1)):
            a,b = sorted((i,j),key=lambda e: sigma[e])
            if (w[a]<=0 or w[b]<=0 or max(w[a],w[b])/min(w[a],w[b])>1.10 or sigma[b]-sigma[a]<.03):
                continue
            if not (zs[0] < 0 and sigma[b] < zs[1] and min(quota(zs[0])[[a,b]])>1):
                continue
            pairs.append([layer,int(a),int(b),float(quant[0][b]-quant[0][a]),float(quant[1][b]-quant[1][a])])
            diff = sample_quantiles[:,:,b] - sample_quantiles[:,:,a]
            bootstrap_hits += (diff[0]<0) & (diff[1]>0)
    good = sum(lo<0 and hi>0 for _,_,_,lo,hi in pairs)
    return dict(gamma=.75,budgets=[8,64],eligible_pairs=len(pairs),layers=len(set(p[0] for p in pairs)),
                both_directions=good,paired_window_bootstrap_ci=np.quantile(bootstrap_hits/len(pairs),[.025,.975]).tolist()
                if pairs else None,pairs=pairs)


def main():
    top, ninth = load_routes()
    counts = np.array([[np.bincount(x.ravel(),minlength=64) for x in w] for w in top])
    assert counts.shape == (256,16,64) and np.all(counts.sum(-1)==4096)
    frozen=np.stack([fit(counts[:192,layer],80,16)["history_drop"] for layer in range(16)])
    np.save(DATA/"frozen-layout.npy",frozen,allow_pickle=False)
    output = []
    for b in (512,1024,2048,4096):
        k, unit = b//512,b*8//64
        grouped = counts.reshape(-1,k,16,64).sum(1)
        train, test = grouped[:192//k],grouped[192//k:]
        for r in (0,8,16,32,64):
            for cf in (.75,1.,1.25):
                cap = int(np.floor(cf*unit))
                policies = ["fixed_id","history_split","history_drop"]
                if r==16 and cf==1.25:
                    policies.append("history_drop+p2c")
                by_policy = {label:np.empty((len(test),16,2)) for label in policies}
                for layer in range(16):
                    fits = fit(train[:,layer],cap,r)
                    for label, store in by_policy.items():
                        copies = fits[label.split("+")[0]]
                        assert copies.sum()==64+r and copies.min()>=1
                        for t,c in enumerate(test[:,layer]):
                            if "+" in label:
                                idx = slice(192+t*k,192+(t+1)*k)
                                c = reroute(top[idx,layer].reshape(b,8),ninth[idx,layer].reshape(b),copies)
                            store[t,layer]=measures(c,copies,cap,unit)
                for label,v in by_policy.items():
                    rows=v.mean(1)
                    output.append(dict(B=b,R=r,cf=cf,policy=label,windows=len(test),drop=float(rows[:,0].mean()),
                                       peak_cf=float(rows[:,1].mean()),window_means=rows.tolist()))
    result=dict(replay=output,heterogeneity=heterogeneity(counts),reversal=reversal(counts))
    (DATA/"replay.json").write_text(json.dumps(result,allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
