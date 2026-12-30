"""Bayesian Bradley-Terry: skill = beta*x + e, e~N(0,s^2). HMC for e + interleaved updates for s. Valid when pairing depends only on observed results and x."""
import numpy as np
def mcmc(i,j,y,n,side=None,x=None,it=700,burn=250,seed=0,s=1.0,L=8):
    rng=np.random.default_rng(seed); e=rng.normal(0,.1,n); b=.8 if x is not None else 0.; c=0.
    dx=(x[i]-x[j]) if x is not None else 0.; sd=side if side is not None else 0.
    deg=np.bincount(i,minlength=n)+np.bincount(j,minlength=n)
    ll=lambda eta:(y*eta-np.logaddexp(0,eta)).sum()
    eps=.25; O=[];keep=np.zeros(n);nk=0;acc=0
    for t in range(it):
        off=b*dx+c*sd; M=deg*.2+1/s**2   # mass = approx precision
        def gr(e):
            eta=off+e[i]-e[j]; g=y-1/(1+np.exp(-eta)); return ll(eta)-(e@e)/2/s**2, np.bincount(i,g,n)-np.bincount(j,g,n)-e/s**2
        p=rng.normal(0,1,n)*np.sqrt(M); U0,g=gr(e); H0=U0-(p*p/M).sum()/2; q=e
        h=eps*rng.uniform(.7,1.3)
        for l in range(L):
            p=p+h/2*g; q=q+h*p/M; U1,g=gr(q); p=p+h/2*g
        a=U1-(p*p/M).sum()/2-H0; ok=np.log(rng.random())<a; acc+=ok
        if ok: e=q
        if t<burn: eps*=np.exp(.05*(min(1,np.exp(min(a,0)))-.75))
        # centred s
        s=np.sqrt((e@e)/2/rng.gamma((n-1)/2))
        # non-centred s, then beta, c
        d=e[i]-e[j]; 
        for _ in range(3):
            f=np.exp(rng.normal(0,.03)); o=b*dx+c*sd
            if np.log(rng.random())<ll(o+f*d)-ll(o+d)+np.log(f): s*=f; e=e*f; d=d*f
        for w in ('b','c'):
            if (w=='b' and x is None) or (w=='c' and side is None): continue
            z=dx if w=='b' else sd; eta=b*dx+c*sd+d; pr=1/(1+np.exp(-eta)); I=(pr*(1-pr)*z*z).sum()
            st=rng.normal(0,1.5/np.sqrt(I))
            if np.log(rng.random())<ll(eta+st*z)-ll(eta): 
                if w=='b': b+=st
                else: c+=st
            if w=='b':  # move along ridge: shift b, compensate e
                st=rng.normal(0,.6*s/np.sqrt((x@x))); e2=e-st*x
                if np.log(rng.random())<(e@e-e2@e2)/2/s**2: b+=st; e=e2
        if t>=burn: O.append((s,b,c)); keep+=e+(b*x if x is not None else 0); nk+=1
    O=np.array(O); return dict(s=O[:,0],b=O[:,1],c=O[:,2],th=keep/nk,acc=acc/it)
