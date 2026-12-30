"""How long must a VGC set be to tell as much as one chess game?"""
import numpy as np
from math import comb
from scipy.optimize import brentq
gx,gw=np.polynomial.hermite_e.hermegauss(81); gw=gw/gw.sum(); s=lambda x:1/(1+np.exp(-x))
def pn(p,N): k=(N+1)//2; return sum(comb(N,j)*p**j*(1-p)**(N-j) for j in range(k,N+1))
ideal=lambda N:N*comb(N-1,(N-1)//2)/2**(N-1)
def amp(N,w,d=.02):
    lo=lambda n:(lambda q:np.log(q/(1-q)))((gw*pn(s(d+w*gx),n)).sum()); return lo(N)/lo(1)
def omega(two0,skill_diff_sd):
    T=brentq(lambda t:(gw*(s(t*gx)**2+(1-s(t*gx))**2)).sum()-two0,.05,4); return np.sqrt(max(T*T-skill_diff_sd**2,0)),T
if __name__=="__main__":
    print('ideal',{N:round(ideal(N),2) for N in range(1,52,2)})
    # typical skill difference of paired players, from model 2-0 share (sw2: .544-.55) 
    for m in (.544,.55,.56):
        _,sk=omega(m,0); w,T=omega(.5879,sk); print('model 2-0',m,'pair diff sd',round(sk,2),'matchup sd',round(w,2),{N:round(amp(N,w),2) for N in (3,5,7,9,11,15,21,31,51,101)})
    for wt in (1.21,1.39,1.44): print('matchup sd implied by measured Bo3 multiplier',wt,round(brentq(lambda w:amp(3,w)-wt,0.01,4),2))
