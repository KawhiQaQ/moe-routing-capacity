"""Reproduce local experiments. Run from any directory with Python 3, NumPy, SciPy and a C++17 compiler."""
import csv
import ctypes as ct
import hashlib
import heapq
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.request import urlopen

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, log_ndtr

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
SEED = 20261208
NATIVE = tempfile.TemporaryDirectory()
LIB = Path(NATIVE.name) / "replay.so"
subprocess.run(["c++", "-std=c++17", "-O3", "-shared", "-fPIC", str(ROOT/"sim/token_events.cpp"), "-o", str(LIB)], check=True)
kernel = ct.CDLL(str(LIB)).replay
i32 = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
f64 = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
kernel.argtypes = [ct.c_int]*7 + [i32]*4 + [f64]
kernel.restype = None


def replay(first, second, source, copies, mode=1, cap=-1, ticks=8, network=False, chips=8):
    e = len(copies)
    arrays = [np.ascontiguousarray(x, dtype=np.int32) for x in (first, second, source, copies)]
    assert len(first) == len(second) == len(source) and np.min(copies) >= 1
    assert all(x.min() >= 0 and x.max() < e for x in arrays[:2])
    assert source.min() >= 0 and source.max() < chips and (mode != 2 or cap >= 0)
    out = np.zeros(4)
    kernel(len(first), e, chips, mode, cap, ticks, int(network), *arrays, out)
    return out


def write(name, header, rows):
    DATA.mkdir(parents=True, exist_ok=True)
    count = 0
    with (DATA / (name+".csv")).open("w", newline="") as f:
        w = csv.writer(f); w.writerow(header.split())
        for row in rows:
            w.writerow(row); count += 1
    print(f"{name}: {count} observations", flush=True)


def rem(u, tau):
    logits = u * (tau * np.sqrt(2*np.log(len(u))))
    w = np.exp(logits-logits.max())
    return w / w.sum()


def profiles():
    rng = np.random.default_rng(SEED)
    for e in [128, 512, 2048, 8192, 32768, 131072, 524288]:
        k = np.arange(1, e+1)
        for rep in range(24):
            u, v = np.sort(rng.normal(size=(2,e)), axis=1)[:,::-1]
            for a,b in [(0,.65),(.2,.45),(.45,.45),(.45,.8),(.7,.85),(1.,1.),(1.2,1.2)]:
                p, q = rem(u,a).cumsum(), rem(v,b).cumsum()
                for r in [-1, .5, .8]:
                    R = 0 if r < 0 else int(e**r)
                    val = e*p*q/(k+R)
                    j = val.argmax()
                    s = np.sqrt(1-max(r,0))
                    t = min(s, a+b)
                    phi = t*t-max(t-a,0)**2-max(t-b,0)**2
                    yield e,rep,a,b,r,R,val[j],k[j], np.log(val[j])/np.log(e),phi


def gaussian_prob(u, rho, panels=384, w=None):
    # Common integration thresholds, bounded by the maximum mean plus/minus 10 max standard deviations.
    e = len(u)
    rho = np.broadcast_to(rho,(e,))
    mu = np.sqrt(rho)*u
    if w is not None: mu = mu + np.log(w)/np.sqrt(2*np.log(e))
    sd = np.sqrt(1-rho)
    grid = np.linspace(mu.max()-10*sd.max(), mu.max()+10*sd.max(), panels+1)
    logcdf = np.zeros(grid.size)
    for j in range(0,e,256):
        z = (grid-mu[j:j+256,None])/sd[j:j+256,None]
        logcdf += log_ndtr(z).sum(0)
    probs = np.empty(e)
    for j in range(0,e,256):
        z = (grid-mu[j:j+256,None])/sd[j:j+256,None]
        density = np.exp(logcdf-log_ndtr(z)-z*z/2)/np.sqrt(2*np.pi)/sd[j:j+256,None]
        probs[j:j+256] = np.trapezoid(density, grid, axis=1)
    assert abs(probs.sum()-1)<2e-7
    return probs/probs.sum()


def gaussians():
    rng = np.random.default_rng(SEED+1)
    for e in [64,256,1024,4096,16384]:
        k = np.arange(1,e+1)
        for rep in range(12):
            u = rng.normal(size=e)
            for rho in [.09,.25,.49]:
                p = gaussian_prob(u,rho)
                if rep == 0:
                    assert abs(p-gaussian_prob(u,rho,768)).sum()<1e-6
                p = np.sort(p)[::-1]
                for theta in [.05,.20,.35,.50,.65,.80,.95]:
                    drop = np.maximum(p-e**(theta-1),0).sum()
                    yield e,rep,rho,theta,e*p[0],max(e*p.cumsum()**2/k),drop,int(drop==0)


def traffic():
    rng=np.random.default_rng(SEED+3)
    for family in ["shared", "independent_hot", "uniform_backup", "eight_sequences", "markov", "joint_matrix"]:
        e=64; chips=8; ones=np.ones(e,dtype=int)
        for mu in [16,128,1024]:
            n=e*mu
            for rep in range(32):
                ps=[rem(rng.normal(size=e),.55) for _ in range(8)]
                if family in ("eight_sequences","markov"):
                    states=rng.integers(8,size=n)
                    if family=="markov":
                        changes=np.flatnonzero(rng.random(n)<.0125)
                        starts=np.unique(np.r_[0,changes]); states=np.repeat(states[starts],np.diff(np.r_[starts,n]))
                    a=np.empty(n,dtype=int); b=a.copy()
                    for j,p in enumerate(ps):
                        mask=states==j
                        a[mask]=rng.choice(e,mask.sum(),p=p); b[mask]=rng.choice(e,mask.sum(),p=p)
                    src=states
                else:
                    p=ps[0]; a=rng.choice(e,n,p=p); src=rng.integers(chips,size=n)
                    q=ps[1] if family=="independent_hot" else np.full(e,1/e) if family=="uniform_backup" else p
                    b=rng.choice(e,n,p=q)
                    if family=="joint_matrix":
                        mat=np.stack([rem(rng.normal(size=e),.85) for _ in range(e)])
                        for j in range(e):
                            mask=a==j; b[mask]=rng.choice(e,mask.sum(),p=mat[j])
                for mode,cf in [(0,-1),(1,-1),(0,1.2),(1,1.2),(2,1.2),(1,2.),(2,2.)]:
                    run_net=mu==16
                    for ticks in ([2,64] if run_net else [8]):
                        peak,drop,bar,hops=replay(a,b,src,ones,mode,cap=-1 if cf<0 else int(cf*mu),
                                                  ticks=ticks,network=run_net,chips=chips)
                        yield family,mu,rep,mode,cf,ticks,int(run_net),peak/mu,drop/n,bar,hops


def logloss(w,s,m,g):
    t=(np.log(w/(g*m))-.5*s*s)/s
    return w*ndtr(t+s)-g*m*ndtr(t)


def int_alloc(w,s,R,g,policy):
    m=np.ones(len(w),dtype=int)
    def gain(i):
        if policy=="marginal": return logloss(w[i],s[i],m[i],g)-logloss(w[i],s[i],m[i]+1,g)
        return w[i]/m[i]
    h=[(-gain(i),i) for i in range(len(w))]; heapq.heapify(h)
    for _ in range(R):
        _,i=heapq.heappop(h); m[i]+=1; heapq.heappush(h,(-gain(i),i))
    return m


def allocations():
    rng=np.random.default_rng(SEED+4)
    w=np.repeat([1.5,1,.5],100); s=np.repeat([.1,1.2,.1],100); g=1.2
    for R in [0,6,12,24,30,75,150,300,600]:
        budget=len(w)+R
        def capacities(z): return np.maximum(1,w*np.exp(z*s-s*s/2)/g)
        z=brentq(lambda t: capacities(t).sum()-budget,-50,50) if R else -np.inf
        continuous=capacities(z)
        coef=brentq(lambda t: np.maximum(1,t*w).sum()-budget,0,100)
        candidates=[("continuous",continuous),("proportional",np.maximum(1,coef*w)),
                    ("integer_marginal",int_alloc(w,s,R,g,"marginal")),("split_hottest",int_alloc(w,s,R,g,"split"))]
        for rep in range(32):
            loads=w*np.exp(s*rng.normal(size=(256,len(w)))-.5*s*s)
            for label,m in candidates:
                yield R,rep,label,z,m[0],m[100],m[200],logloss(w,s,m,g).mean(),np.maximum(loads-g*m,0).mean()


def trace_rows():
    base="https://raw.githubusercontent.com/Helldez/BigMoeOnEdge/645e53ce7f46cfe593d5608b208073b56c662d6a/docs/bench-data/2026-07-15-route-trace/"
    hashes={"gemma":"0f20f2e604d72084ca3bb1ad99540d5d70d2ee66f7003d55f5d51582b8a0af20",
            "gptoss":"e5446f184d0f5327506637f0ca8c4a5a053373ed45cddf73c2199f20ce706e5e",
            "qwen":"38257865c1447b5659b19696392f63df3bfcc1763b8050cb5a463b0aa999ead9"}
    cache=Path(tempfile.gettempdir())/"moe-public-traces"; cache.mkdir(exist_ok=True)
    for name,digest in hashes.items():
        f=cache/(name+".route.csv")
        if not f.exists(): f.write_bytes(urlopen(base+f.name,timeout=45).read())
        raw=f.read_bytes(); assert hashlib.sha256(raw).hexdigest()==digest
        lines=raw.decode().splitlines(); e=int(re.search(r'n_expert=(\d+)',lines[1]).group(1))
        rows=csv.DictReader(line for line in lines if not line.startswith("#"))
        groups={}
        for row in rows:
            if int(row['phase'])==1:
                groups.setdefault(int(row['layer']),{}).setdefault(int(row['step']),[]).append(int(row['expert']))
        for layer,steps in groups.items():
            ordered=[steps[s] for s in sorted(steps)]
            snapshots=[np.bincount(np.concatenate(ordered[j:j+16]),minlength=e)
                       for j in range(0,len(ordered)-15,16)]
            size_line=next(line for line in lines if line.startswith(f"# layer={layer} "))
            expert_bytes=int(re.search(r'expert_bytes=(\d+)',size_line).group(1))
            for j,counts in enumerate(snapshots[1:],1):
                history=np.stack(snapshots[:j])
                for R in [e//8,e//4,e//2]:
                    for cf in [1.25,2.0]:
                        cap=int(np.ceil(cf*counts.sum()/e))
                        def empirical(obs):
                            m=np.ones(e,dtype=int)
                            for _ in range(R):
                                benefit=np.clip(obs-cap*m,0,cap).sum(0)
                                # For a zero marginal all remaining marginals are zero on the training data.
                                # Break ties using historical counts per copy, then expert id.
                                best=np.flatnonzero(benefit==benefit.max())
                                i=best[np.argmax(obs[:,best].sum(0)/m[best])]
                                m[i]+=1
                            return m
                        policies=[("fixed_id",int_alloc(np.ones(e),np.ones(e),R,1,"split")),
                                  ("history_split",int_alloc(history.mean(0),np.ones(e),R,1,"split")),
                                  ("history_drop",empirical(history)),
                                  ("oracle_split",int_alloc(counts,np.ones(e),R,1,"split")),
                                  ("oracle_drop",empirical(counts[None,:]))]
                        for label,m in policies:
                            peak=np.ceil(counts/m).max()
                            yield (name,layer,j*16,e,counts.sum(),R,cf,cap,expert_bytes*R,
                                   label,peak,np.maximum(counts-cap*m,0).sum()/counts.sum())



if __name__=="__main__":
    jobs=[("routing_events","family mu rep mode cf compute_ticks network peak_cf drop barrier_ticks link_hops",traffic),
          ("rem_profiles","E rep tau1 tau2 r R bound k exponent predicted",profiles),
          ("gaussian_gates","E rep rho theta top1 hall2 drop zero",gaussians),
          ("sram","R rep policy z m0 m100 m200 expected_drop mc_drop",allocations),
          ("trace_replay","model layer window E assignments R cf cap extra_bytes policy peak drop",trace_rows)]
    for name,header,func in jobs:
        if len(sys.argv)==1 or name in sys.argv[1:]: write(name,header,func())
