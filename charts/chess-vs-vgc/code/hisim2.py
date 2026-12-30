from hisim import *
def f(a):
    sd,seed,ps=a; D,th=ladder(sd,seed,ps=ps,rounds=350,up=.8); r=np.r_[D[:,0],D[:,1]]; t=th[np.r_[D[:,3],D[:,4]].astype(int)]
    kn=np.percentile(r,[50,75,90,95,99]); B,V=fitm(D[:,0],D[:,1],D[:,2],kn); o=[]
    for hi,lo in ((99,90),(95,75),(90,50)):
        A,Z=np.percentile(r,[hi,lo]); g,s=gap(B,V,kn,A,Z); o+=[g,s,t[np.abs(r-A)<12].mean()-t[np.abs(r-Z)<12].mean(),np.diff(np.percentile(th,[lo,hi]))[0]]
    return (ps,sd),o
if __name__=="__main__":
    J=[(s,k,ps) for ps in (True,False) for s in (.6,1.4) for k in range(12)]
    with Pool(4) as p: R=p.map(f,J)
    for c in dict.fromkeys(r[0] for r in R):
        X=np.array([r[1] for r in R if r[0]==c])
        for q,n in enumerate(('1v10','5v25','10v50')):
            e,s,t,u=X[:,4*q:4*q+4].T; print('ps' if c[0] else 'chess',c[1],n,'mean est',e.mean().round(3),'+-',(e.std()/12**.5).round(3),'true by rating',t.mean().round(3),'by skill',u.mean().round(3),'| 95% cover',(abs(e-t)<1.96*s).mean().round(2))
