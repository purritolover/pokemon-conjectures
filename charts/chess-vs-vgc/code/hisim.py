from hi import *
from multiprocessing import Pool
def ladder(sd,seed,n=9000,rounds=500,per=1500,noise=15,up=.4,ps=True,tail=0.):
    rng=np.random.default_rng(seed); th=rng.normal(0,sd,n); act=rng.gamma(.8,1,n)+.05; act/=act.sum()
    R=np.full(n,1000. if ps else 1500.); G=np.zeros(n); o=[]
    for r in range(rounds):
        q=rng.choice(n,per,replace=False,p=act); q=q[np.argsort(R[q]+rng.normal(0,noise,per))]; i,j=q[::2],q[1::2]; f=rng.random(len(i))<.5; i,j=np.where(f,i,j),np.where(f,j,i)
        y=(rng.random(len(i))<1/(1+np.exp(th[j]-th[i])))*1.; ex=1/(1+10**((R[j]-R[i])/400))
        o.append(np.c_[R[i],R[j],y,i,j,np.full(len(i),r)])
        for a,s in ((i,1),(j,-1)):
            k=(np.where(R[a]<1100,50,np.where(R[a]<1300,40,32)) if ps else np.where(G[a]<20,60,12)); R[a]=R[a]+k*s*(y-ex); G[a]+=1
        if ps: R=np.maximum(R,1000)
    D=np.concatenate(o); D=D[(D[:,5]>rounds*.3)&(rng.random(len(D))<up)]
    return D,th
def one(a):
    sd,seed,ps=a; D,th=ladder(sd,seed,ps=ps); r=np.r_[D[:,0],D[:,1]]; t=th[np.r_[D[:,3],D[:,4]].astype(int)]
    kn=np.percentile(r,[50,75,90,95,99]); B,V=fitm(D[:,0],D[:,1],D[:,2],kn); o=[]
    for hi,lo in ((99,90),(95,75),(90,50)):
        A,Z=np.percentile(r,[hi,lo]); g,s=gap(B,V,kn,A,Z); tr=t[np.abs(r-A)<12].mean()-t[np.abs(r-Z)<12].mean(); tq=np.diff(np.percentile(t,[lo,hi]))[0]
        o.append(f'top{100-hi} v top{100-lo}: est {g:.3f}±{s:.3f} true-by-rating {tr:.3f} true-by-skill {tq:.3f}')
    return a,len(D),'rating sd',round(r.std()),o
if __name__=="__main__":
    with Pool(4) as p:
        for x in p.imap(one,[(s,k,ps) for ps in (True,False) for s,k in ((.4,1),(.6,2),(1.4,3))]): print(*x[:4]); print('   ','\n    '.join(x[4]),flush=True)
