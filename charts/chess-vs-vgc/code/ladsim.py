# simulate a ladder: Elo K, pairing among currently similar ratings, only a fraction of games saved
from core import *
import sys
from multiprocessing import Pool
def lad(a):
    sd,seed,up=a; rng=np.random.default_rng(seed); n=6000; th=rng.normal(0,sd,n); act=rng.gamma(.7,1,n)+.05; act/=act.sum()
    R=np.full(n,1000.); out=[]
    for r in range(240):
        q=rng.choice(n,1200,replace=False,p=act); q=q[np.argsort(R[q]+rng.normal(0,25,1200))]; i,j=q[::2],q[1::2]
        f=rng.random(600)<.5; i,j=np.where(f,i,j),np.where(f,j,i)
        y=(rng.random(600)<1/(1+np.exp(th[j]-th[i])))*1.; ex=1/(1+10**((R[j]-R[i])/400))
        out.append(pd.DataFrame(dict(a=i,b=j,y=y,ra=R[i],rb=R[j],t=r)))
        R[i]=np.maximum(R[i]+32*(y-ex),1000); R[j]=np.maximum(R[j]-32*(y-ex),1000)
    D=pd.concat(out); D=D[rng.random(len(D))<up]
    o=[]
    for k in (5,10):
        s=split(D,k); v=run(s) ; pl=np.unique(np.r_[s.a,s.b]); o.append((sd,k,len(pl),len(s),'true sd of these players',round(th[pl].std(),3),'est split',round(v['sd'],3)))
        e=kcore(D,k); pl=np.unique(np.r_[e.a,e.b]); o.append((sd,k,len(pl),len(e),'true',round(th[pl].std(),3),'est mean',round(run(e,'mean')['sd'],3),'none',round(run(e,'none')['sd'],3)))
    return o
if __name__=="__main__":
    with Pool(4) as p:
        for o in p.imap(lad,[(.4,1,.4),(.7,2,.4),(1.1,3,.4)]): print(*o,sep='\n',flush=True)
