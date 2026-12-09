"""Large-E lower and upper certificates, with unrelated context-to-expert rankings."""
import numpy as np
from run_cpu import SEED, write, rem


def rank_cuts():
    rng=np.random.default_rng(SEED+26)
    for e in [128,512,2048,8192,32768,131072,524288]:
        k=np.arange(1,e+1); x=k/e
        for rep in range(12):
            other=rng.permutation(e)
            for a,b in [(.15,.25),(.3,.4),(.35,.65),(.5,.7),(.2,1.)]:
                P=x**a; Q=x**b
                p=np.diff(np.r_[0,P]); q=np.empty(e); q[other]=np.diff(np.r_[0,Q])
                # U_k is the union of the top k of each list. Add each label once,
                # at min(rank_1,rank_2). These are feasible cuts in the real topology.
                rank2=np.empty(e,dtype=int); rank2[other]=np.arange(e)
                enters=np.minimum(np.arange(e),rank2)
                count=np.bincount(enters,minlength=e).cumsum()
                pu=np.bincount(enters,p,minlength=e).cumsum()
                qu=np.bincount(enters,q,minlength=e).cumsum()
                for r in [0.,.5,.8]:
                    R=int(e**r)
                    upper=max(e*P*Q/(k+R))
                    lower=max(e*pu*qu/(count+R))
                    C=max(1,(R/e)**(a+b-1))
                    assert C/3-1e-8 <= lower <= upper+1e-8 and upper <= C+1e-8
                    yield e,rep,a,b,r,R,C,lower,upper


if __name__=="__main__":
    write("rank_phase","E rep a b r R scale lower upper",rank_cuts())
