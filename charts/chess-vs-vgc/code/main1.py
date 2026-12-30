from sw2 import *; from mc import mcmc
IT=dict(it=3500,burn=800)
def q(v): return [round(float(z),3) for z in np.percentile(v,[2.5,50,97.5])]
def vg(a):
    lvl,within,seed=a; f=(lambda s:(M.ev+'@'+s).values) if within else (lambda s:s.values)
    u,k=np.unique(np.r_[f(M.a),f(M.b)],return_inverse=True); i,j=k[:len(M)],k[len(M):]; n=len(u)
    if lvl=='match': r=mcmc(i,j,M.y.values,n,seed=seed,**IT)
    elif lvl=='game1': r=mcmc(i,j,M.g1.values,n,seed=seed,**IT)
    else:
        I=np.repeat(i,M.seq.str.len());J=np.repeat(j,M.seq.str.len()); y=(np.array(list(''.join(M.seq)))=='A')*1.
        r=mcmc(I,J,y,n,seed=seed,**IT)
    return 'VGC',lvl,'within-event' if within else 'pooled','n',n,'spread',q(r['s']),'halves',q(r['s'][:1350])[1],q(r['s'][1350:])[1]
def ch(a):
    kind,within,seed=a; d=L[L.kind.isin(kind)].copy(); d['ev']=d.ev.str.extract(r'(\S+)$')[0]
    c=d.groupby('ev').size(); pl=pd.concat([d[['ev','a']].set_axis(['ev','p'],axis=1),d[['ev','b']].set_axis(['ev','p'],axis=1)]).drop_duplicates().groupby('ev').size()
    d=d[d.ev.isin(pl.index[(pl>=12)&(2*c/pl>=3)])].sort_values('t'); f=(lambda s:(d.ev+'@'+s).values) if within else (lambda s:s.values)
    u,k=np.unique(np.r_[f(d.a),f(d.b)],return_inverse=True); m=len(d); i,j=k[:m],k[m:]; n=len(u)
    w=pd.DataFrame(dict(p=k,r=np.r_[d.ra,d.rb]*K,e=np.r_[d.ev,d.ev],t=np.r_[np.arange(m),np.arange(m)])).sort_values('t').groupby('p').first()
    x=w.r-(w.groupby('e').r.transform('mean') if within else w.r.mean()); x=x.values
    r=mcmc(i,j,d.y.values,n,side=np.ones(m),x=x,seed=seed,**IT); tot=np.sqrt(r['s']**2+r['b']**2*x.var())
    return 'CHESS',kind,'within-event' if within else 'pooled','events',d.ev.nunique(),'n',n,'games',m,'spread',q(tot),'halves',q(tot[:1350])[1],q(tot[1350:])[1],'s',q(r['s'])[1],'b',q(r['b'])[1],'draws',round((d.y==.5).mean(),3)
if __name__=="__main__":
    J=[(vg,(l,w,1)) for l in ('match','games') for w in (False,True)]+[(ch,(k,w,1)) for k in (['Rapid swiss'],['Blitz swiss']) for w in (False,True)]
    with Pool(4) as p:
        for r in [p.apply_async(f,(a,)) for f,a in J]: print(*r.get(),flush=True)
