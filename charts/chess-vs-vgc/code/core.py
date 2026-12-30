import numpy as np, pandas as pd
from bt import fit,enc
K=np.log(10)/400
def kcore(d,k):
    while True:
        c=pd.concat([d.a,d.b]).value_counts(); g=set(c.index[c>=k]); n=len(d)
        d=d[d.a.isin(g)&d.b.isin(g)]
        if len(d)==n: return d
def setup(d,mode='first'):
    d=d.sort_values('t'); u,i,j=enc(d.a.values,d.b.values); n=len(u)
    if 'ra' in d and mode!='none':
        L=pd.DataFrame(dict(p=np.r_[i,j],r=np.r_[d.ra.values,d.rb.values].astype(float),o=np.r_[np.arange(len(d))]*1 if 0 else np.r_[np.arange(len(d)),np.arange(len(d))])).sort_values('o')
        g=L.groupby('p').r; x=(g.first() if mode=='first' else g.mean() if mode=='mean' else g.last()).values*K; x=x-x.mean()
    else: x=None
    return i,j,d.y.values.astype(float),x,n
def sim(i,j,x,n,b,tau,c,side,rng,pd_=0.):
    th=(b*x if x is not None else 0)+rng.normal(0,tau,n); eta=th[i]-th[j]+c*side; p=1/(1+np.exp(-eta))
    # draws: keep mean score p; draw prob capped
    dr=np.minimum(pd_,2*np.minimum(p,1-p))*(pd_>0); q=p-dr/2; U=rng.random(len(i))
    return np.where(U<q,1.,np.where(U<q+dr,.5,0.))
def ii(i,j,y,x,n,side,rounds=6,seed=0,verbose=False):
    """indirect inference: find (beta,tau) whose simulated refits match the real fit"""
    r=fit(i,j,y,x,n,side); tb,tt=r['beta'],r['tau']; b,t=tb,tt; pdr=(y==.5).mean()*1.3 if (y==.5).any() else 0.
    H=[]
    for k in range(rounds):
        s=fit(i,j,sim(i,j,x,n,b,t,r['c'],side,np.random.default_rng(seed+k),pdr),x,n,side)
        b+=float(np.clip(tb-s['beta'],-.2,.2)); b=min(max(b,-.5),2.5); t=float(np.clip(t*np.clip(tt/s['tau'],.7,1.4),.02,4)); H.append((b,t))
    H=np.mean(H[2:],0)
    return dict(beta=H[0] if x is not None else 0.,tau=H[1],raw=(tb,tt),c=r['c'],n=n,m=len(i),r=r)
def spread(R,x,seed=0):
    rng=np.random.default_rng(seed); X=x if x is not None else np.zeros(R['n'])
    th=(R['beta']*np.repeat(X,20))+rng.normal(0,R['tau'],20*len(X)); q=np.percentile(th,[10,50,84,90,99])
    return dict(sd=th.std(),d90_50=q[3]-q[1],d99_50=q[4]-q[1],d90_10=q[3]-q[0])
def run(d,mode='first',white=0.):
    i,j,y,x,n=setup(d,mode); side=np.full(len(i),white); R=ii(i,j,y,x,n,side); s=spread(R,x)
    return dict(players=n,games=len(i),beta=R['beta'],tau=R['tau'],c=R['c'],**s)

def split(d,k):
    """rating = mean displayed rating in the first half (by time); outcomes from the second half only"""
    d=d.sort_values('t'); h=len(d)//2; A,B=d.iloc[:h],d.iloc[h:]
    L=pd.concat([A[['a','ra']].set_axis(['p','r'],axis=1),A[['b','rb']].set_axis(['p','r'],axis=1)]).groupby('p').r.agg(['mean','size'])
    m=L[L['size']>=k]['mean']; B=B[B.a.isin(m.index)&B.b.isin(m.index)]; B=kcore(B,max(k//2,2))
    return B.assign(ra=B.a.map(m),rb=B.b.map(m))
