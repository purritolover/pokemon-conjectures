# exact check of the 1.5 prediction (independent games)
import math
L=lambda p:math.log(p/(1-p))
for P in (.55,.6,.7,.8,.9,.95):
    lo,hi=.5,1
    for _ in range(60):
        m=(lo+hi)/2
        if 3*m*m-2*m**3<P: lo=m
        else: hi=m
    print(P,'needs single-game',round(lo,3),'ratio of log-odds',round(L(P)/L(lo),3))
