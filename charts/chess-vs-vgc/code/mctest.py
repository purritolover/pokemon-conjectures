from sw2 import *; from mc import mcmc
def one(a):
    sd,nm,sz=a; rng=np.random.default_rng(int(sd*100)); nE=40; R=6
    ev=np.repeat(np.arange(nE),sz); E=Ev.__new__(Ev); E.eid=ev; E.cnt=np.full(len(ev),R); E.groups=[np.flatnonzero(ev==e) for e in range(nE)]; n=len(ev)
    th=rng.normal(0,sd,n); 
    if nm=='swiss': i,j,y=E.sim(th,rng,play_match); x=None
    else:
        x=th+rng.normal(0,.5*sd,n); i,j,y=dutch(E,x,rng,lambda d,r:None,0) if 0 else (None,)*3
        # dutch on x, results on th
        i,j,y=dutch2(E,th,x,rng); x=x-x.mean()
    r=mcmc(i,j,y,n,x=x,it=5000,burn=1000); tot=np.sqrt(r['s']**2+(r['b']**2*x.var() if x is not None else 0))
    r0=mcmc(i,j,y,n,it=2000,burn=500) if x is not None else r
    return a,'true',round(th.std(),3),'est',np.percentile(tot,[2.5,50,97.5]).round(3),'s,b',round(np.median(r['s']),3),round(np.median(r['b']),3),'halves',np.round([np.median(tot[:2000]),np.median(tot[2000:])],3),'no-rating est',round(np.median(r0['s']),3),'acc',round(r['acc'],2)
def dutch2(E,th,x,rng):
    n=len(th); 
    class H: pass
    # reuse dutch by pairing on x: noise=0 with th replaced, outcomes from true skill
    look=dict(); sc=np.zeros(n); I=[];J=[];Y=[]
    for r in range(E.cnt.max()):
        ii=[];jj=[]
        for g in E.groups:
            h=g[np.lexsort((-x[g],-sc[g]))]; carry=[]
            for v in np.unique(sc[g])[::-1]:
                G=sorted(carry+list(h[sc[h]==v]),key=lambda t:-x[t]); m=len(G)//2; ii+=G[:m]; jj+=G[m:2*m]; carry=G[2*m:]
        ii=np.array(ii);jj=np.array(jj); y=play_match(th[ii]-th[jj],rng); sc[ii]+=y; sc[jj]+=1-y; I.append(ii);J.append(jj);Y.append(y)
    return map(np.concatenate,(I,J,Y))
if __name__=="__main__":
    with Pool(4) as p:
        for o in p.imap(one,[(s,nm,60) for s in (.5,.9,1.7) for nm in ('swiss','dutch')]): print(*o,flush=True)
