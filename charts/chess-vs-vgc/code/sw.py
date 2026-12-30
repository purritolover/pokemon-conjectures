"""Swiss events. Same estimator for both games, bias removed by re-simulating the events WITH Swiss pairing."""
import json,glob,numpy as np,pandas as pd,sys
from bt import fit
K=np.log(10)/400
def limitless():
    meta={t['id']:t for t in json.load(open('lim/list.json'))}; o=[]
    for f in glob.glob('lim/*.json'):
        k=f[4:-5]
        if k=='list': continue
        for m in json.load(open(f)):
            a,b,w=m.get('player1'),m.get('player2'),m.get('winner')
            if not a or not b: continue
            g=[v.get('winner') for _,v in sorted((m.get('games') or {}).items())]
            o.append((k,m['phase'],m['round'],a,b,w,sum(x==a for x in g),sum(x==b for x in g),''.join('A' if x==a else 'B' if x==b else '?' for x in g),meta[k]['date'],meta[k]['players']))
    return pd.DataFrame(o,columns='ev phase rnd a b w ga gb seq date size'.split())
class Ev:
    """structure: events, and how many rounds each entrant played"""
    def __init__(s,ev,a,b):
        L=pd.DataFrame(dict(ev=np.r_[ev,ev],p=np.r_[a,b])); c=L.groupby(['ev','p']).size()
        s.pid=c.index.get_level_values(1).values; s.eid=c.index.get_level_values(0).values; s.cnt=c.values
        s.groups=[np.flatnonzero(s.eid==e) for e in np.unique(s.eid)]
    def sim(s,th,rng,play):
        """th per entrant; play(i,j)->score in [0,1] for i, plus extras. returns arrays"""
        sc=np.zeros(len(s.cnt)); left=s.cnt.copy(); I=[];J=[];Y=[]; 
        maxr=s.cnt.max(); used=[set() for _ in s.groups]
        for r in range(maxr+2):
            ii=[];jj=[]
            for gi,g in enumerate(s.groups):
                h=g[left[g]>0]
                if len(h)<2: continue
                h=h[np.argsort(-(sc[h]+rng.random(len(h))*.4))]; h=list(h); U=used[gi]
                while len(h)>1:
                    x=h.pop(0)
                    for q in range(min(len(h),12)):
                        if (x,h[q]) not in U: break
                    else: q=0
                    z=h.pop(q); U.add((x,z));U.add((z,x)); ii.append(x);jj.append(z)
            if not ii: break
            ii=np.array(ii);jj=np.array(jj); y=play(th[ii]-th[jj],rng); sc[ii]+=y; sc[jj]+=1-y; left[ii]-=1; left[jj]-=1
            I.append(ii);J.append(jj);Y.append(y)
        return np.concatenate(I),np.concatenate(J),np.concatenate(Y)
sig=lambda x:1/(1+np.exp(-x))
def play_match(d,rng): return (rng.random(len(d))<sig(d))*1.
def play_draw(pd_,wh):
    def f(d,rng):
        p=sig(d+wh); dr=np.minimum(pd_,2*np.minimum(p,1-p)*.9); u=rng.random(len(d)); q=p-dr/2
        return np.where(u<q,1.,np.where(u<q+dr,.5,0.))
    return f
def tau(i,j,y,n,side=0.): return fit(i,j,y,None,n,side,tau=1.)['tau']
def calibrate(E,ids,target,play,rng,lo=.05,hi=4.,side=0.,steps=9,reps=2):
    """find true spread whose simulated events give the observed fitted spread"""
    u,k=np.unique(ids,return_inverse=True)
    def f(s):
        v=[]
        for _ in range(reps):
            i,j,y=E.sim(rng.normal(0,s,len(u))[k],rng,play); v.append(tau(k[i],k[j],y,len(u),side))
        return np.mean(v)
    for _ in range(steps):
        m=np.sqrt(lo*hi) if lo>.2 else (lo+hi)/2
        if f(m)<target: lo=m
        else: hi=m
    return (lo+hi)/2
