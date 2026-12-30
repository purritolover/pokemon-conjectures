import main1
from main1 import *
main1.IT.update(it=2400,burn=600)
def lad(a):
    if a=='li':
        o=[]
        for k in ('Rapid game','Blitz game'):
            d=L[L.kind==k]; x=(d.ra-d.rb).values*K
            for nm,m in (('all',np.ones(len(d),bool)),('gap>150',np.abs(x)>150*K)):
                b=slope_c(x[m],d.y.values[m]); 
                w=pd.concat([d[['a','ra']].set_axis(['p','r'],axis=1),d[['b','rb']].set_axis(['p','r'],axis=1)]).drop_duplicates('p').r
                o.append((k,nm,'beta',round(b,3),'players rating sd',round(w.std()),'beta*sd',round(b*w.std()*K,3),'n players',len(w)))
        return o
    from ps0 import D
    o=[]
    for k in ('gen9vgc2026regf','gen9vgc2026regfbo3'):
        d=D[D.fm==k].sort_values('t'); x=(d.ra-d.rb).values*K; b=slope_c(x,d.y.values)
        L2=pd.concat([d[['a','ra']].set_axis(['p','r'],axis=1),d[['b','rb']].set_axis(['p','r'],axis=1)]); g=L2.groupby('p').r; w=g.mean()
        for c in (1,5,10): z=w[g.size()>=c]; o.append((k,'>=%d games'%c,'beta',round(b,3),'sd',round(z.std()),'beta*sd',round(b*z.std()*K,3),len(z)))
    return o
def slope_c(x,y):
    b=c=0.
    for _ in range(20):
        p=1/(1+np.exp(-(b*x+c))); w=p*(1-p); X=np.c_[x,np.ones(len(x))]; s=np.linalg.solve((X*w[:,None]).T@X,X.T@(y-p)); b+=s[0];c+=s[1]
    return b
def vsub(a):
    global M
    M0=limitless(); M0['w']=M0.w.astype(str); M0=M0[M0.w.notna()].sort_values(['ev','phase','rnd'])
    if a=='incl. unscored matches': d=M0[(M0.w==M0.a)|(M0.w==M0.b)].copy(); d['seq']=np.where(d.w==d.a,'A','B'); d['y']=(d.w==d.a)*1.
    elif a=='swiss rounds only': d=main1.M[main1.M.phase==1]
    elif a=='players with 3+ events':
        z=main1.M; e=pd.concat([z[['a','ev']].set_axis(['p','e'],axis=1),z[['b','ev']].set_axis(['p','e'],axis=1)]).drop_duplicates().groupby('p').size(); g=set(e.index[e>=3]); d=z[z.a.isin(g)&z.b.isin(g)]
    main1.M=d.reset_index(drop=True); return a,[vg((l,False,2)) for l in (('match',) if 'unsc' in a else ('match','games'))]
def csub(a):
    d=main1.L; r=d.y-1/(1+10**((d.rb-d.ra)/400)); bad=((d.da/r).abs()>45)|((d.db/r).abs()>45)
    if a=='no new accounts': b=pd.concat([d.a[(d.da/r).abs()>45],d.b[(d.db/r).abs()>45]]); s=set(b); main1.L=d[~d.a.isin(s)&~d.b.isin(s)]
    if a=='events 40+': 
        s=d[d.kind.str.contains('swiss')]; pl=pd.concat([s[['ev','a']].set_axis(['ev','p'],axis=1),s[['ev','b']].set_axis(['ev','p'],axis=1)]).drop_duplicates().groupby('ev').size(); main1.L=d[d.ev.isin(pl.index[pl>=40])]
    return a,[ch((['Rapid swiss'],w,2)) for w in (False,True)]
if __name__=="__main__":
    J=[(vsub,x) for x in ('incl. unscored matches','swiss rounds only','players with 3+ events')]+[(csub,x) for x in ('no new accounts','events 40+')]+[(lad,'li'),(lad,'ps')]
    with Pool(4,maxtasksperchild=1) as p:
        for r in [p.apply_async(f,(a,)) for f,a in J]:
            print(*(lambda v: v if isinstance(v,list) else [v[0],*v[1]])(r.get()),sep='\n   ',flush=True)
