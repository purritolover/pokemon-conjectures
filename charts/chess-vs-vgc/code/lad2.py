from core import *; from mc import mcmc
import ladsim2, sys
from multiprocessing import Pool
IT=dict(it=1600,burn=500)
def q(v): return [round(float(z),3) for z in np.percentile(v,[2.5,50,97.5])]
def go(s,side=None):
    i,j,y,x,n=setup(s,'first'); r=mcmc(i,j,y,n,x=x,side=None if side is None else np.full(len(i),side),**IT); tot=np.sqrt(r['s']**2+r['b']**2*x.var()); return n,len(i),'spread',q(tot),'s',q(r['s'])[1],'b',q(r['b']),'rating sd',round(x.std()/K)
def simjob(a):
    ns={'__name__':'x'}; exec(ladsim2.src.replace("D=D[rng.random(len(D))<up]","D=D[rng.random(len(D))<up]; return D,th"),ns); D,th=ns['lad'](a); s=split(D,6); return 'SIM true',a[0],go(s)
def ps(a):
    from ps0 import D
    return a,go(split(D[(D.fm==a[0])],a[1]))
def li(a):
    L=pd.read_pickle('li.pkl'); d=L[L.ev.str.startswith(a[0])&~L.ev.str.contains('http')]; 
    if a[1]=='day': d=d.iloc[:120000]
    return a,go(split(d,a[2]),1.)
if __name__=="__main__":
    J=[(simjob,(.35,1,.6)),(simjob,(.5,2,.6)),(simjob,(.8,3,.6)),(simjob,(1.6,4,.6))]+[(ps,(f,6)) for f in ('gen9vgc2026regf','gen9vgc2026regi','gen9vgc2026regfbo3')]+[(li,('Rapid game','all',2)),(li,('Blitz game','all',4))]
    with Pool(4) as p:
        for r in [p.apply_async(f,(a,)) for f,a in J]: print(*r.get(),flush=True)
