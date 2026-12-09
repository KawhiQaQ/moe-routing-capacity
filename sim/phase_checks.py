"""Independent oracles for the integer transition, offline flow and SRAM losses."""
from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from run_cpu import SEED, write, replay, int_alloc, logloss, gaussian_prob


def partitions(total, count, lower=1):
    if count == 1:
        if total >= lower: yield (total,)
        return
    for x in range(lower,total//count+1):
        for rest in partitions(total-x,count-1,x): yield (x,)+rest


def integer_checks():
    for h in range(2,10):
        for m in [1,2]:
            for u in range(h):
                frac=Fraction(u,h)
                eta0=Fraction(h,m*h+u)
                for eta in sorted({Fraction(0),Fraction(1,4),Fraction(1,2),eta0,
                                   eta0*Fraction(9,10), min(1,eta0*Fraction(11,10)),Fraction(1)}):
                    demand=[(1-eta)*Fraction(k,h)+eta*Fraction(k,h)**2 for k in range(1,h+1)]
                    # Exchangeability makes the k lightest sites the worst cut of cardinality k.
                    opt=min(max(w/int(cap) for w,cap in zip(demand,np.cumsum(n)))
                            for n in partitions(m*h+u,h))
                    theory=max((1-eta*frac)/(h*m),Fraction(1,m*h+u))
                    assert opt==theory and ((opt==Fraction(1,m*h+u))==(u==0 or eta>=eta0))
                    yield h,m,u,float(eta),float(eta0),float(h*opt),str(opt),str(theory)


def threshold_replay():
    rng=np.random.default_rng(SEED+21)
    for h in [16,64]:
        copies=np.r_[np.ones(h//2),np.full(h//2,2)]
        for mu in [32,256,2048]:
            for rep in range(32):
                n=h*mu
                a,b=rng.integers(h,size=(2,n)); mask=rng.random(n); src=rng.integers(8,size=n)
                for eta in [0,.25,.5,.625,2/3,.75,.875,1]:
                    peak,_,_,_=replay(a,np.where(mask<eta,b,a),src,copies)
                    yield h,mu,rep,eta,peak/mu,max(1-eta/2,2/3)


def exact_offline(a,b,e,caps):
    pairs,count=np.unique(np.sort(np.stack((a,b),axis=1),axis=1),axis=0,return_counts=True)
    t=len(pairs); sink=t+e+1; source=0
    rows=[]; cols=[]; vals=[]
    def edge(x,y,v): rows.append(x); cols.append(y); vals.append(v)
    for j,((x,y),v) in enumerate(zip(pairs,count),1):
        edge(source,j,v); edge(j,1+t+x,v)
        if y!=x: edge(j,1+t+y,v)
    for i,v in enumerate(caps): edge(1+t+i,sink,v)
    return len(a)-maximum_flow(csr_matrix((vals,(rows,cols)),shape=(sink+1,sink+1)),source,sink).flow_value


def flow_checks():
    rng=np.random.default_rng(SEED+22)
    for rep in range(240):
        e=2+rep%7; n=e*(9+rep%19); p=rng.dirichlet(np.full(e,.7))
        a=rng.choice(e,n,p=p); b=rng.choice(e,n,p=p)
        copies=rng.integers(1,4,size=e); cap=max(1,int(n/copies.sum()))
        flow=exact_offline(a,b,e,cap*copies)
        mask=np.arange(1<<e)
        forced=np.zeros(len(mask),dtype=int)
        for i,j in zip(a,b): forced+=(((mask>>i)&(mask>>j))&1)
        total=((mask[:,None]>>np.arange(e))&1)@(cap*copies)
        assert max(forced-total)==flow
        pro=replay(a,b,np.zeros(n,int),copies,1,cap)[1]
        reactive=replay(a,b,np.zeros(n,int),copies,2,cap)[1]
        assert min(pro,reactive)>=flow
        yield rep,e,n,cap,flow,int(pro),int(reactive)


def reactive_separation():
    rng=np.random.default_rng(SEED+23)
    for n in [300,3000,30000,300000]:
        for rep in range(32):
            a,b=(rng.random((2,n))>=2/3).astype(int); src=np.zeros(n,int)
            for cf in [1.,1.1,1.2,4/3]:
                cap=int(round(cf*n/2))
                pro=replay(a,b,src,[1,1],1,cap)[1]/n
                react=replay(a,b,src,[1,1],2,cap)[1]/n
                yield n,rep,cf,pro,react,(4/9)*max(0,1-3*cf/4)


def crossover():
    rng=np.random.default_rng(SEED+24)
    for e in [64,256,1024,4096,16384]:
        for rep in range(12):
            u=rng.normal(size=e)
            w=np.resize([1.5,1,.5],e); w/=w.mean()
            s=np.resize([.15,.8,1.2],e)
            p=gaussian_prob(u,s*s/(2*np.log(e)),w=w)
            raw=w*np.exp(s*u-s*s/2)
            yield e,rep,abs(e*p-raw).mean(),np.corrcoef(np.log(e*p),np.log(raw))[0,1],raw.mean()


def sram_checks():
    rng=np.random.default_rng(SEED+25)
    for rep in range(180):
        e=3+rep%3; R=1+rep%5
        w=np.exp(rng.normal(size=e)); w/=w.mean(); s=rng.uniform(.2,1.6,e); g=1.2
        m=int_alloc(w,s,R,g,"marginal"); value=logloss(w,s,m,g).sum()
        best=np.inf
        for bars in combinations(range(R+e-1),e-1):
            copies=np.diff([-1,*bars,R+e-1])
            best=min(best,logloss(w,s,copies,g).sum())
        assert abs(value-best)<1e-11
        yield rep,e,R,value,best


if __name__=="__main__":
    write("integer_exact","h m u eta eta_c critical_cf exact_fraction formula_fraction",integer_checks())
    write("integer_tokens","h mu rep eta peak_cf theory_cf",threshold_replay())
    write("flow_oracle","rep E B capacity offline online reactive",flow_checks())
    write("reactive_limit","B rep cf proactive reactive fluid_reactive",reactive_separation())
    write("crossover","E rep l1 log_correlation unnormalized_mean",crossover())
    write("sram_oracle","rep E R integer_greedy exhaustive",sram_checks())
