"""High-rating comparison. For games between players with pre-game ratings Ra,Rb: logit P = m(Ra)-m(Rb)+c*side.
m is piecewise linear in rating (knots at top-share cutoffs). Conditioning only on the ratings the ladder pairs on,
so neither matchmaking nor a rating cutoff biases m. m(top 1%)-m(top 10%) = average edge of one over the other."""
import numpy as np, pandas as pd
K=np.log(10)/400
def basis(R,kn):
    # integral basis: length of each segment covered below R
    e=np.r_[-np.inf,kn,np.inf]; out=[]
    for l,h in zip(e[:-1],e[1:]):
        out.append(np.clip(R,l if np.isfinite(l) else kn[0]-1e4,h if np.isfinite(h) else 1e5)-(l if np.isfinite(l) else kn[0]))
    return np.stack(out,1)*K
def fitm(ra,rb,y,kn,side=0.):
    X=basis(ra,kn)-basis(rb,kn); 
    if side: X=np.c_[X,np.ones(len(X))*side]
    keep=np.abs(X).sum(0)>0; X=X[:,keep]; b=np.zeros(X.shape[1])
    for _ in range(25):
        p=1/(1+np.exp(-X@b)); H=(X*(p*(1-p))[:,None]).T@X+1e-9*np.eye(len(b)); s=np.linalg.solve(H,X.T@(y-p)); b+=s
        if abs(s).max()<1e-8: break
    V=np.linalg.inv(H); B=np.zeros(len(keep)); B[keep]=b; VV=np.zeros((len(keep),)*2); VV[np.ix_(keep,keep)]=V
    return B,VV
def gap(B,V,kn,a,b):
    w=(basis(np.array([float(a)]),kn)-basis(np.array([float(b)]),kn))[0]; w=np.r_[w,np.zeros(len(B)-len(w))]
    return w@B,np.sqrt(w@V@w)
