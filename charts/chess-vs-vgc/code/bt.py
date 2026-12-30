import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import cg
# skill_i = beta*x_i + e_i, e~N(0,tau^2); logit P(i beats j)=skill_i-skill_j + c*side ; y in[0,1]
def fit(i,j,y,x,n,side=0.,wt=None,iters=40,tau=0.8,free=True):
    m=len(i); wt=np.ones(m) if wt is None else wt
    e=np.zeros(n); b=0.7 if x is not None else 0.; c=0.
    X=x if x is not None else np.zeros(n); d=X[i]-X[j]
    tr=[]
    for it in range(iters):
        for _ in range(3 if it<5 else 1):
            eta=np.clip(b*d+e[i]-e[j]+c*side,-30,30); p=1/(1+np.exp(-eta)); g=wt*(y-p); w=wt*p*(1-p)
            # joint newton over (e,b,c) by block coordinate
            G=np.bincount(i,g,n)-np.bincount(j,g,n)-e/tau**2
            D=np.bincount(i,w,n)+np.bincount(j,w,n)+1/tau**2
            A=sp.csr_matrix((np.r_[-w,-w],(np.r_[i,j],np.r_[j,i])),shape=(n,n))+sp.diags(D)
            s,_i=cg(A,G,M=sp.diags(1/D),maxiter=60,rtol=1e-5); e=e+s
            eta=np.clip(b*d+e[i]-e[j]+c*side,-30,30); p=1/(1+np.exp(-eta)); g=wt*(y-p); w=wt*p*(1-p)
            if x is not None:
                # profile direction for beta: GLS regression via marginal: solve A u = Z
                z=w*d; Z=np.bincount(i,z,n)-np.bincount(j,z,n)
                u,_i=cg(A,Z,M=sp.diags(1/D),maxiter=60,rtol=1e-5)
                S=(w*d*d).sum()-Z@u; r=(g*d).sum()-u@(np.bincount(i,g,n)-np.bincount(j,g,n)-e/tau**2)
                st=r/S; b+=st; e-=u*st
            if np.any(side): c+=(g*side).sum()/(w*side*side).sum()
        # stochastic trace of A^-1 (Hutchinson, fixed probes)
        rng=np.random.default_rng(1); v=0
        for k in range(4):
            q=rng.choice([-1.,1.],n); s,_i=cg(A,q,M=sp.diags(1/D),maxiter=60,rtol=1e-4); v+=(q@s)/n/4
        # EM with acceleration: tau^2_new = sum e^2/(n - tr/tau^2)
        t2=(e@e)/max(n-n*v/tau**2,1e-3*n); 
        nt=np.sqrt(max(t2,1e-4)); tr.append(nt)
        if it>8 and abs(nt-tau)<2e-4: tau=nt;break
        tau=nt
    return dict(beta=b,tau=tau,c=c,e=e,var=1/D,it=it,S=S if x is not None else None)
def enc(a,b):
    u,k=np.unique(np.r_[a,b],return_inverse=True); return u,k[:len(a)],k[len(a):]
if __name__=="__main__":
    rng=np.random.default_rng(0)
    for n,m,tau in [(3000,30000,.6),(3000,12000,.6),(3000,12000,1.2),(20000,60000,.5)]:
        x=rng.normal(0,1,n); th=.8*x+rng.normal(0,tau,n)
        o=np.argsort(x+rng.normal(0,.15,n)); pos=rng.integers(0,n-60,m); i=o[pos]; j=o[pos+rng.integers(1,60,m)]
        f=rng.random(m)<.5; i,j=np.where(f,i,j),np.where(f,j,i)
        y=(rng.random(m)<1/(1+np.exp(-(th[i]-th[j])))).astype(float)
        r=fit(i,j,y,x,n); print(n,m,'true .8',tau,'got',round(r['beta'],3),round(r['tau'],3),r['it'])
