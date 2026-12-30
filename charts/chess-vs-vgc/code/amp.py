# does a best of three really stretch an edge 1.5x? skills fitted on half the events, tested on the other half
from sw2 import *; from fe import fit_fixed
import scipy.optimize as so
def slope(d,y): return so.minimize_scalar(lambda b:-(y*b*d-np.logaddexp(0,b*d)).sum(),bounds=(-1,8),method='bounded').x
rng=np.random.default_rng(0); T=[]
def once(M,rng):
    ev=rng.permutation(M.ev.unique()); A=set(ev[:len(ev)//2]); o=[]
    for tr,te in ((M[M.ev.isin(A)],M[~M.ev.isin(A)]),(M[~M.ev.isin(A)],M[M.ev.isin(A)])):
        u,k=np.unique(np.r_[tr.a.values,tr.b.values],return_inverse=True); e,_=fit_fixed(k[:len(tr)],k[len(tr):],tr.y.values,len(u),np.zeros(len(tr)),.8)
        s=pd.Series(e,u); t=te[te.a.isin(u)&te.b.isin(u)]; o.append(t.assign(d=t.a.map(s)-t.b.map(s)))
    return pd.concat(o)
R=[]
for r in range(12):
    t=once(M,rng); g=t.seq.str.len()==3; fl=np.where(g,(t.seq.str[2]=='A'),np.nan)
    R.append((slope(t.d.values,t.g1.values),slope(t.d.values,t.y.values),slope(t.d[g].values,(t.seq[g].str[2]=='A').values*1.),len(t)))
R=np.array(R); print('slope game1, match, game3 | n',R.mean(0).round(3),'amplification',(R[:,1]/R[:,0]).mean().round(3))
B=[]
for r in range(60):
    x=t.sample(frac=1,replace=True,random_state=r); B.append(slope(x.d.values,x.y.values)/slope(x.d.values,x.g1.values))
print('bootstrap',np.percentile(B,[2.5,97.5]).round(3))
s=M.seq; print('2-0 share',s.isin(['AA','BB']).mean().round(4),'| winner of game1 wins game2',((s.str[0]==s.str[1])).mean().round(3),'| winner of game 2 wins game 3',(s[s.str.len()==3].str[1]==s[s.str.len()==3].str[2]).mean().round(3))
