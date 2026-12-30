from core import *
def ridge(i,j,y,n,side,sd=3.):
    return fit_fixed(i,j,y,n,side,sd)
import scipy.sparse as sp
from scipy.sparse.linalg import spsolve,cg
def fit_fixed(i,j,y,n,side,sd):
    e=np.zeros(n); c=0.
    for it in range(25):
        eta=np.clip(e[i]-e[j]+c*side,-30,30); p=1/(1+np.exp(-eta)); g=y-p; w=np.maximum(p*(1-p),1e-6)
        G=np.bincount(i,g,n)-np.bincount(j,g,n)-e/sd**2; D=np.bincount(i,w,n)+np.bincount(j,w,n)+1/sd**2
        A=sp.csr_matrix((np.r_[-w,-w],(np.r_[i,j],np.r_[j,i])),shape=(n,n))+sp.diags(D)
        s,_=cg(A,G,M=sp.diags(1/D),maxiter=300,rtol=1e-4); s=np.clip(s,-2,2); e+=s
        if np.any(side): c+=(g*side).sum()/(w*side**2).sum()
        if np.abs(s).max()<1e-3: break
    return e-e.mean(),c
def fe(d,k,white=0.,sd=3.,seed=0,reps=2):
    """player skills as free parameters; games split at random in two halves; covariance of the two
    independent estimates = true variance of skill, whatever the matchmaking"""
    d=kcore(d,k); u,i,j=enc(d.a.values,d.b.values); n=len(u); y=d.y.values.astype(float); side=np.full(len(d),white)
    C=[];rng=np.random.default_rng(seed)
    for r in range(reps):
        h=rng.random(len(d))<.5
        a,_=fit_fixed(i[h],j[h],y[h],n,side[h],sd); b,_=fit_fixed(i[~h],j[~h],y[~h],n,side[~h],sd)
        C.append((np.mean(a*b),a.std()*b.std()))
    e,c=fit_fixed(i,j,y,n,side,sd)
    v=np.mean([x[0] for x in C]); 
    return dict(k=k,players=n,games=len(d),sd=np.sqrt(max(v,0)),rel=v/np.mean([x[1] for x in C]),full_sd=e.std(),c=c),u,e
