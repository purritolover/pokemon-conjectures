from ladsim import *
import ladsim
from fe import fe
src=open('ladsim.py').read()
def one(a):
    import types
    ns={'__name__':'x'}; exec(src.replace("D=D[rng.random(len(D))<up]","D=D[rng.random(len(D))<up]; return D,th"),ns); D,th=ns['lad'](a); o=[]
    for k in (10,20):
        r,u,e=fe(D,k); o.append((a[0],k,r['players'],r['games'],'true',round(th[u].std(),3),'est',round(r['sd'],3),'full',round(r['full_sd'],3),'rel',round(r['rel'],2)))
    return o
if __name__=="__main__":
    with Pool(4) as p:
        for o in p.imap(one,[(.4,1,.6),(.7,2,.6),(1.1,3,.6),(1.8,4,.6)]): print(*o,sep='\n',flush=True)
