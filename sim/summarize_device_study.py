"""Summarize the new full-forward and cross-device runs without plotting."""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr


def interval(values):
    return np.quantile(values,[.025,.975]).tolist()


def load_records(root,folder):
    return [json.loads((root/folder/f"window-{192+w}.json").read_text()) for w in range(64)]


def stats(raw,k,layouts,domains):
    series={}
    counts={}
    for w,rows in enumerate(raw):
        assert len({(r['R'],r['cap_per_copy'],r['eta']) for r in rows})==len(rows)
        for r in rows:
            budget,cap,eta=r['R'],r['cap_per_copy'],r['eta']
            key=(budget,cap,eta)
            layout=layouts[budget]
            assert r['window']==w+192
            offered=np.asarray([l['offered'] for l in r['layers']])
            skipped=sum(l['skipped'] for l in r['layers'])
            changes=sum(l['changed'] for l in r['layers'])
            assert layout.shape==offered.shape and (layout.sum(1)==64+budget).all()
            assert (offered.sum(1)==512*k).all()
            assert skipped==(0 if cap is None else np.maximum(offered-cap*layout,0).sum())
            v=series.setdefault(key,np.full((64,5),np.nan))
            v[w,:2]=np.asarray(r['nll_sum'])/255
            v[w,2]=skipped/(len(layout)*512*k)
            v[w,3]=(((offered+layout-1)//layout).max(1)/(512*k/64)).mean()
            v[w,4]=changes/(len(layout)*512)
            counts.setdefault(key,[]).append(offered)
    draws=np.random.default_rng(91793).integers(64,size=(10000,64))
    output=[]
    for key,v in series.items():
        assert np.isfinite(v).all()
        ref=series[(key[0],key[1],0.)]
        diff=v[:,:2]-ref[:,:2]
        delta=diff.mean(1)
        mean=float(v[:,:2].mean())
        groups={}
        for dom in ('text','math','code'):
            mask=domains==dom
            den=mask.sum(1)[draws].sum(1)
            groups[dom]=dict(requests=int(mask.sum()),delta_nll=float(diff[mask].mean()),
                ci=interval((diff*mask).sum(1)[draws].sum(1)/den))
        output.append(dict(R=key[0],cap_per_copy=key[1],eta=key[2],nll=mean,ppl=float(np.exp(mean)),
                 delta_nll=float(delta.mean()),delta_nll_ci=interval(delta[draws].mean(1)),
                 actual_skipped=float(v[:,2].mean()),offered_peak_cf=float(v[:,3].mean()),
                 rerouted_last_slot=float(v[:,4].mean()),domains=groups))
    return output,series,counts


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["deepseek","olmoe"])
    p.add_argument("data",type=Path)
    p.add_argument("--reference",type=Path)
    args=p.parse_args()
    root=args.data
    deep=args.mode=="deepseek"
    base=root if deep else args.reference
    records=json.loads((base/"requests.json").read_text())['requests']
    tokens=np.load(base/"requests.npy")
    assert len({r['group_sha256'] for r in records})==len({r['sha256'] for r in records})==512
    assert all(r['split']==('history' if i<384 else 'holdout') and hashlib.sha256(x.astype('<i4').tobytes()).hexdigest()==r['sha256']
               for i,(r,x) in enumerate(zip(records,tokens)))
    dom=np.array([r['domain'] for r in records[384:]]).reshape(64,2)
    layout=np.load(base/"frozen-layout.npy")
    layouts={0:np.ones_like(layout),16:layout}
    result,vs,counts=stats(load_records(root,"quality" if deep else "capped"),6 if deep else 8,layouts,dom)
    out=dict(quality_targets=32640,holdout_windows=64,results=result)
    if deep:
        assert len(vs)==12
        np.testing.assert_array_equal(vs[(0,None,0.)][:,:3],vs[(16,None,0.)][:,:3])
        np.testing.assert_array_equal(counts[(0,None,0.)],counts[(16,None,0.)])
        replay=json.loads((root/"replay.json").read_text())
        out["matched_request_documents"]=sum(r['same_source_as_olmoe'] for r in records)
        out["heterogeneity_layer_median_spearman"]=float(np.median(replay['heterogeneity']['layer_rank_correlations']))
        out["reversal"]={k:v for k,v in replay['reversal'].items() if k!='pairs'}
        window_diffs=[]
        pairs=np.asarray(replay["reversal"]["pairs"],dtype=float).reshape(-1,5)
        hits={key:0 for key in ("all_64","first_32","last_32")}
        for l in range(27):
            with np.load(root/"traces"/f"layer-{l+1:02d}.npz") as arc:
                top=arc['top6'].reshape(256,512,6)
            all_counts=np.stack([np.bincount(t.ravel(),minlength=64) for t in top])
            trace_counts=all_counts[192:]
            native=np.asarray(counts[(0,None,0.)])[:,l]
            window_diffs.append(np.abs(trace_counts-native).sum(1)/(2*3072))
            layer_pairs=pairs[pairs[:,0]==l]
            if len(layer_pairs):
                history=all_counts[:192]/48
                w=history.mean(0)
                sigma=np.sqrt(np.log1p(history.var(0)/np.maximum(w*w,1e-15)))
                def total(z):
                    return np.maximum(1,(w/.75)*np.exp(z*sigma-.5*sigma*sigma)).sum()
                qs=[ndtr(brentq(lambda z:total(z)-64-r,-100,100)) for r in (8,64)]
                a,b=layer_pairs[:,1:3].astype(int).T
                for key,part in (("all_64",trace_counts),("first_32",trace_counts[:32]),("last_32",trace_counts[32:])):
                    values=np.quantile(part/48,qs,axis=0)/np.maximum(w,1e-10)
                    changes=values[:,b]-values[:,a]
                    hits[key]+=int(((changes[0]<0)&(changes[1]>0)).sum())
                    if key=="all_64":
                        np.testing.assert_allclose(changes.T,layer_pairs[:,3:5],rtol=1e-8,atol=1e-10)
        assert hits["all_64"]==out["reversal"]["both_directions"]
        out["reversal_fixed_pair_split_hits"]=hits
        out["native_trace_vs_forward_count_tv"]=float(np.mean(window_diffs))
        assert len(replay['replay'])==184
        draws=np.random.default_rng(20261208)
        effects=[]
        for b in [512,1024,2048,4096]:
            for r in [0,8,16,32,64]:
                matches=[v for v in replay['replay'] if (v['B'],v['R'],v['cf'])==(b,r,1.25)]
                arrays={v['policy']:np.asarray(v['window_means'])[:,0] for v in matches}
                baseline=arrays['history_split']
                indices=draws.integers(len(baseline),size=(10000,len(baseline)))
                for method in ('history_drop','history_drop+p2c'):
                    if method not in arrays:continue
                    diff=baseline-arrays[method]
                    effects.append(dict(B=b,R=r,method=method,baseline_drop=float(baseline.mean()),
                                        drop=float(arrays[method].mean()),absolute_reduction=float(diff.mean()),
                                        relative_reduction=float(diff.mean()/baseline.mean()) if baseline.mean()>0 else None,
                                        paired_ci=interval(diff[indices].mean(1))))
        out["holdout_effects_cf1p25"]=effects
    else:
        assert len(vs)==4
        ref_result,ref_vs,ref_counts=stats(load_records(base,"capped"),8,layouts,dom)
        comparisons=[]
        draws=np.random.default_rng(91793).integers(64,size=(10000,64))
        for key,v in vs.items():
            ref=ref_vs[key]
            zero=(key[0],key[1],0.)
            d=((v[:,:2]-vs[zero][:,:2])-(ref[:,:2]-ref_vs[zero][:,:2])).mean(1)
            tv=np.abs(np.array(counts[key])-np.array(ref_counts[key])).sum(-1)/(2*4096)
            comparisons.append(dict(R=key[0],cap_per_copy=key[1],eta=key[2],nll_new=float(v[:,:2].mean()),
                    nll_v100=float(ref[:,:2].mean()),mean_count_tv=float(tv.mean()),
                    delta_nll_effect_difference=float(d.mean()),paired_ci=interval(d[draws].mean(1))))
        out["v100_results"]=[r for r in ref_result if r['eta'] in (0.,1.)]
        out['cross_device']=comparisons
    (root/"summary.json").write_text(json.dumps(out,indent=2,allow_nan=False)+"\n")


if __name__=="__main__":
    main()
