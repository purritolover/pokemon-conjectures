from sw import *
import warnings; warnings.filterwarnings('ignore')
from multiprocessing import Pool
OK=['AA','BB','ABA','BAA','BAB','ABB']
M=limitless(); M=M[M.seq.isin(OK)].sort_values(['ev','phase','rnd']).reset_index(drop=True); M['y']=(M.ga>M.gb)*1.; M['g1']=(M.seq.str[0]=='A')*1.
L=pd.read_pickle('li.pkl'); L['kind']=L.ev.str.replace(r' ?https\S+','',regex=True)
def bo3(rec):
    def f(d,rng):
        p=sig(d); g=rng.random((3,len(d)))<p; rec.append((g[0]*1.,(g[0]==g[1]))); return (g.sum(0)>=2)*1.
    return f
def boot(d,rng):
    e=d.ev.unique(); g=dict(tuple(d.groupby('ev'))); o=[]
    for k,x in enumerate(rng.choice(e,len(e))):
        z=g[x].copy(); z['ev']=f'{k}|'+z.ev; o.append(z)
    return pd.concat(o,ignore_index=True)
def vgc(a):
    seed,within=a; rng=np.random.default_rng(seed); d=M if seed==0 else boot(M,rng)
    if seed and not within: d=M.sample(frac=1,replace=True,random_state=seed).sort_index()
    f=(lambda s:d.ev+'@'+s) if within else (lambda s:s)
    E=Ev(d.ev.values,f(d.a).values,f(d.b).values); u,k=np.unique(E.pid,return_inverse=True)
    ix=lambda s:np.searchsorted(u,s.values); i,j=ix(f(d.a)),ix(f(d.b)); n=len(u)
    tm=tau(i,j,d.y.values,n); t1=tau(i,j,d.g1.values,n)
    sm=calibrate(E,E.pid,tm,play_match,rng)
    lo,hi=.05,3.
    for _ in range(9):
        m=(lo+hi)/2; v=[];q=[]
        for _r in range(2):
            rec=[]; a1,b1,y=E.sim(rng.normal(0,m,n)[k],rng,bo3(rec)); v.append(tau(k[a1],k[b1],np.concatenate([r[0] for r in rec]),n)); q.append(np.mean(np.concatenate([r[1] for r in rec])))
        if np.mean(v)<t1: lo=m
        else: hi=m
    return dict(seed=seed,within=within,players=n,matches=len(d),raw_match=tm,raw_g1=t1,sd_match=sm,sd_game=(lo+hi)/2,amp=sm/((lo+hi)/2),two0_real=d.seq.isin(['AA','BB']).mean(),two0_model=np.mean(q))
class EvD(Ev): pass
def dutch(E,th,rng,play,noise):
    """pairing: score group, then top half v bottom half by (noisy) rating"""
    x=th+rng.normal(0,noise,len(th)); sc=np.zeros(len(th)); left=E.cnt.copy(); I=[];J=[];Y=[]
    for r in range(E.cnt.max()):
        ii=[];jj=[]
        for g in E.groups:
            h=g[left[g]>0]
            if len(h)<2: continue
            h=h[np.lexsort((-x[h],-sc[h]))]; s=sc[h]; p=0
            out=[]; carry=[]
            for v in np.unique(s)[::-1]:
                G=carry+list(h[s==v]); G.sort(key=lambda t:-x[t]); m=len(G)//2; out+=list(zip(G[:m],G[m:2*m])); carry=G[2*m:]
            for a,b in out: ii.append(a);jj.append(b)
        if not ii: break
        ii=np.array(ii);jj=np.array(jj); f=rng.random(len(ii))<.5; ii,jj=np.where(f,ii,jj),np.where(f,jj,ii)
        y=play(th[ii]-th[jj],rng); sc[ii]+=y; sc[jj]+=1-y; left[ii]-=1; left[jj]-=1; I.append(ii);J.append(jj);Y.append(y)
    return np.concatenate(I),np.concatenate(J),np.concatenate(Y)
def chess(a):
    seed,kind=a; rng=np.random.default_rng(seed); d=L[L.kind==kind].copy(); d['ev']=d.ev.str.extract(r'(\S+)$')[0]
    c=d.groupby('ev').size(); pl=pd.concat([d[['ev','a']].set_axis(['ev','p'],axis=1),d[['ev','b']].set_axis(['ev','p'],axis=1)]).drop_duplicates().groupby('ev').size()
    d=d[d.ev.isin(pl.index[(pl>=12)&(2*c/pl>=3)])].sort_values('t')
    if seed: d=boot(d,rng)
    A,B=(d.ev+'@'+d.a).values,(d.ev+'@'+d.b).values
    E=Ev(d.ev.values,A,B); u,k=np.unique(E.pid,return_inverse=True); i,j=np.searchsorted(u,A),np.searchsorted(u,B); n=len(u)
    pd_=(d.y==.5).mean()*1.4; pl_=play_draw(pd_,.08); t=tau(i,j,d.y.values,n,1.)
    out={}
    for nm in ('random','dutch'):
        lo,hi=.2,5.
        for _ in range(8):
            m=(lo+hi)/2; v=[]
            for _r in range(2):
                th=rng.normal(0,m,n)[k]; a1,b1,y=E.sim(th,rng,pl_) if nm=='random' else dutch(E,th,rng,pl_,.4*m); v.append(tau(k[a1],k[b1],y,n,1.))
            if np.mean(v)<t: lo=m
            else: hi=m
        out['sd_'+nm]=(lo+hi)/2
    w=pd.concat([d.assign(p=A)[['p','ra','ev']].rename(columns={'ra':'r'}),d.assign(p=B)[['p','rb','ev']].rename(columns={'rb':'r'})]).drop_duplicates('p')
    return dict(seed=seed,kind=kind,events=d.ev.nunique(),entrants=n,games=len(d),draws=(d.y==.5).mean(),raw=t,**out,rating_sd_within=np.sqrt(w.groupby('ev').r.var().mul(w.groupby('ev').size()-1).sum()/(len(w)-w.ev.nunique()))*K)
if __name__=="__main__":
    J=[(vgc,(0,True)),(vgc,(0,False)),(chess,(0,'Rapid swiss')),(chess,(0,'Blitz swiss'))]
    if len(sys.argv)>1: J=[(f,(s,x)) for s in range(1,9) for f,x in ((vgc,True),(vgc,False),(chess,'Rapid swiss'),(chess,'Blitz swiss'))]
    with Pool(4) as p:
        R=[p.apply_async(f,(a,)) for f,a in J]
        for r in R: print({k:(round(float(v),3) if isinstance(v,(float,np.floating)) else v) for k,v in r.get().items()},flush=True)
