from hi2 import *; import sys
from hisim import ladder
from multiprocessing import Pool
def prep(d,cut,min_n):
    d,A,B=past(d,min_n); c=np.quantile(np.r_[A.r,B.r],cut); m=(A.r.values>=c)&(B.r.values>=c)
    Z=lambda Q:np.c_[Q.r.values-1500,Q.pm.values-Q.r.values,Q.px.values-Q.r.values]*K
    return Z(A[m]),Z(B[m]),d.y.values[m],(A.p.values[m],B.p.values[m])
def sdhat(zA,zB,y,w=None):
    X=np.c_[zA-zB,np.ones(len(y))]; w=np.ones(len(y)) if w is None else w; b=np.zeros(4)
    for _ in range(12): p=1/(1+np.exp(-X@b)); H=(X*(w*p*(1-p))[:,None]).T@X+1e-9*np.eye(4); b+=np.linalg.solve(H,X.T@(w*(y-p)))
    ix=np.r_[zA@b[:3],zB@b[:3]]; W=np.r_[w,w]; mu=(W@ix)/W.sum(); return np.sqrt((W@(ix-mu)**2)/W.sum())
def real(a):
    n,cut=a; zA,zB,y,(pa,pb)=prep(sets[n][0],cut,5 if n[0]=='V' else 1); rng=np.random.default_rng(1)
    u,k=np.unique(np.r_[pa,pb],return_inverse=True); i,j=k[:len(y)],k[len(y):]
    # account-level bootstrap weights (product of exponential weights of the two accounts)
    B=[]
    for _ in range(150): e=rng.exponential(1,len(u)); B.append(sdhat(zA,zB,y,e[i]*e[j]))
    return a,len(y),len(u),sdhat(zA,zB,y),np.array(B)
def simj(a):
    sd,seed,ps=a; D,th=ladder(sd,seed,ps=ps,rounds=500,up=.6); d=pd.DataFrame(D,columns='ra rb y a b t'.split()); 
    o=[]
    for cut in (.75,.9):
        zA,zB,y,(pa,pb)=prep(d,cut,5 if ps else 1); t=th[np.r_[pa,pb].astype(int)]; o+=[sdhat(zA,zB,y),t.std()]
    return (sd,ps),o
if __name__=="__main__":
    with Pool(4) as p:
        S=p.map(simj,[(s,k,ps) for s,ps in ((.6,True),(1.4,False)) for k in range(8)])
        R=p.map(real,[(n,c) for n in ('VGC Reg F game','VGC Reg I game','Rapid','Blitz') for c in (.75,.9)])
    m={c:np.array([o for k,o in S if k==c]).mean(0) for c in dict.fromkeys(k for k,_ in S)}
    for c,v in m.items(): print('SIM',c,'top25 est/true',v[:2].round(3),'top10',v[2:].round(3))
    a,b=m[(.6,True)],m[(1.4,False)]; print('SIM ratio top25 est',(b[0]/a[0]).round(2),'true',(b[1]/a[1]).round(2),'top10 est',(b[2]/a[2]).round(2),'true',(b[3]/a[3]).round(2))
    r={x[0]:x for x in R}
    for x in R: print(x[0],'games',x[1],'accounts',x[2],round(x[3],3),np.percentile(x[4],[2.5,97.5]).round(3))
    from bestof import ideal
    for c in (.75,.9):
        for n in ('Rapid','Blitz'):
            f,i,z=r[('VGC Reg F game',c)],r[('VGC Reg I game',c)],r[(n,c)]; pt=z[3]/((f[3]+i[3])/2); bb=z[4]/((f[4]+i[4])/2); l,h=np.percentile(bb,[2.5,97.5])
            N=lambda v:min(range(1,151,2),key=lambda q:abs(ideal(q)-v)); print('RATIO',c,n,round(pt,2),round(l,2),round(h,2),'best of',N(pt),N(l),N(h))
    for v in (1.39,1.22,1.6,2.01,1.65,2.44,2.39,2.14,2.67,3.39,3.04,3.77): print(v,N(v),end=' | ')
