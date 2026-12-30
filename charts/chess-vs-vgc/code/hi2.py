# better guess of who is strong: current rating plus each account's own past average and peak (earlier games only)
from hireal import *
def past(d,min_n=5):
    d=d.sort_values('t').reset_index(drop=True); n=len(d)
    q=pd.DataFrame(dict(p=np.r_[d.a,d.b],r=np.r_[d.ra,d.rb].astype(float),o=np.r_[np.arange(n),np.arange(n)],sd=np.r_[np.zeros(n),np.ones(n)])).sort_values(['o','sd'])
    g=q.groupby('p').r; q['cnt']=g.cumcount(); q['pm']=(g.cumsum()-q.r)/q.cnt.replace(0,np.nan); q['px']=g.cummax()
    q=q.sort_values(['sd','o']); A,B=q.iloc[:n],q.iloc[n:]
    ok=(A.cnt.values>=min_n)&(B.cnt.values>=min_n); return d[ok],A[ok],B[ok]
def go(d,side,cut,min_n):
    d,A,B=past(d,min_n); c=np.quantile(np.r_[A.r,B.r],cut); m=(A.r.values>=c)&(B.r.values>=c); d,A,B=d[m],A[m],B[m]
    Z=lambda Q:np.c_[Q.r.values-1500,Q.pm.values-Q.r.values,Q.px.values-Q.r.values]*K
    zA,zB=Z(A),Z(B); X=zA-zB; X1=np.c_[X,np.ones(len(X))]
    def lr(X,y):
        b=np.zeros(X.shape[1])
        for _ in range(25): p=1/(1+np.exp(-X@b)); H=(X*(p*(1-p))[:,None]).T@X+1e-9*np.eye(len(b)); b+=np.linalg.solve(H,X.T@(y-p))
        return b,np.linalg.inv(H)
    y=d.y.values; out=[]
    for cols in ([0,3],[0,1,2,3]):
        cc=cols if side else cols[:-1]; b,V=lr(X1[:,cc],y); k=[q for q in cc if q<3]; ix=np.r_[zA[:,k]@b[:len(k)],zB[:,k]@b[:len(k)]]
        out.append((b.round(2),'sd of predicted skill %.3f'%ix.std(),'top10%%-of-these v median %.2f'%(np.quantile(ix,.9)-np.median(ix))))
    return len(d),round(c),out
if __name__=="__main__":
    for n in ('VGC Reg F game','VGC Reg I game','Rapid','Blitz'):
        for cut in (.75,.9): print(n,cut,*go(*sets[n],cut,5 if n[0]=='V' else 1))
    print('--- drop weakest Showdown accounts/appearances')
    for n in ('VGC Reg F game','VGC Reg I game'):
        for dr in (.25,.5,.75):
            _,G,_b=analyse(*sets[n],5,drop=dr); print(n,dr,' '.join(f'{k}:{v[0]:.2f}±{v[1]:.2f}' for k,v in G.items()))
