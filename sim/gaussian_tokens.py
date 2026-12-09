"""Sample Gaussian logits directly; also compare offline two-choice drops with the integer cut frontier."""
import numpy as np
from run_cpu import SEED, gaussian_prob, replay, write
from phase_checks import exact_offline


def gates():
    rng=np.random.default_rng(SEED+27)
    for e in [32,128,512]:
        for rho in [.09,.25,.49]:
            for rep in range(20):
                u=rng.normal(size=e); mean=np.sqrt(rho)*u; sd=np.sqrt(1-rho)
                p=gaussian_prob(u,rho); ps=np.sort(p)[::-1]
                for mu in [16,64]:
                    n=e*mu
                    def draws():
                        chunks=[]
                        for i in range(0,n,256):
                            g=mean+sd*rng.normal(size=(min(256,n-i),e))
                            chunks.append(g.argmax(1))
                        return np.concatenate(chunks)
                    a,b=draws(),draws(); src=np.zeros(n,int)
                    for mode,ref in [(0,e*max(p)),(1,max(e*ps.cumsum()**2/np.arange(1,e+1)))]:
                        peak=replay(a,b,src,np.ones(e,int),mode)[0]/mu
                        for theta in [.2,.4,.6]:
                            cap=int(mu*e**theta)
                            drop=replay(a,b,src,np.ones(e,int),mode,cap)[1]/n
                            yield e,rho,rep,mu,mode,theta,peak,ref,drop


def integer_drops():
    rng=np.random.default_rng(SEED+28); h=16;mu=1024;n=h*mu
    m=np.r_[np.ones(h//2,int),np.full(h//2,2,int)]
    for rep in range(24):
        a,b=rng.integers(h,size=(2,n)); u=rng.random(n)
        for eta in [0,.4,2/3,1.]:
            backup=np.where(u<eta,b,a)
            for cf in [.45,.55,.625,2/3,.72,.8,1.]:
                cap=int(mu*cf); actual=cap/mu
                loss=exact_offline(a,backup,h,cap*m)/n
                th=max(0,1-1.5*actual,(1-eta)/2+eta/4-actual/2)
                yield rep,eta,actual,loss,th


if __name__=="__main__":
    write("gaussian_tokens","E rho rep mu mode theta peak_cf hall_cf drop",gates())
    write("integer_drop","rep eta cf measured_offline fluid_drop",integer_drops())
