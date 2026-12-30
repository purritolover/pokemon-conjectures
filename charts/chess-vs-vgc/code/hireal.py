from hi import *; import warnings; warnings.filterwarnings('ignore')
from ps0 import D as P
P=P.sort_values('t'); L=pd.read_pickle('li.pkl'); L['kind']=L.ev.str.replace(r' ?https\S+','',regex=True)
r=L.y-1/(1+10**((L.rb-L.ra)/400)); nw=pd.concat([L.a[(L.da/r).abs()>25],L.b[(L.db/r).abs()>25]]); nw=set(nw); L['est']=~L.a.isin(nw)&~L.b.isin(nw)
# whole best-of-three sets from the Bo3 ladder
b=P[(P.fm=='gen9vgc2026regfbo3')&(P.series!='')].sort_values(['series','g']); g=b.groupby('series'); f=g.first(); f['wa']=0
wins=b.assign(nm=b.w).groupby(['series','nm']).size().reset_index(name='k'); wins=wins[wins.k==2].drop_duplicates('series').set_index('series').nm
S=f.join(wins.rename('sw'),how='inner'); S=S[(S.sw==S.a)|(S.sw==S.b)]; S['y']=(S.sw==S.a)*1.
sets={'VGC Reg F game':(P[P.fm=='gen9vgc2026regf'],0),'VGC Reg I game':(P[P.fm=='gen9vgc2026regi'],0),'VGC Bo3 whole set':(S,0),'VGC Bo3 ladder single':(b,0),
 'Rapid':(L[L.kind=='Rapid game'],1.),'Blitz':(L[L.kind=='Blitz game'],1.),'Rapid estab':(L[(L.kind=='Rapid game')&L.est],1.),'Blitz estab':(L[(L.kind=='Blitz game')&L.est],1.)}
def acc(d,k):
    q=pd.concat([d[['a','ra']].set_axis(['p','r'],axis=1),d[['b','rb']].set_axis(['p','r'],axis=1)]).groupby('p').r.agg(['mean','size']); return q['mean'][q['size']>=k]
def analyse(d,side,by,drop=0.,shares=(50,75,90,95,99)):
    r=np.r_[d.ra,d.rb] if by=='games' else acc(d,by).values
    if drop: r=r[r>=np.quantile(r,drop)]
    kn=np.percentile(r,shares); B,V=fitm(d.ra.values.astype(float),d.rb.values.astype(float),d.y.values,kn,side)
    return kn,{f'{100-h}v{100-l}':gap(B,V,kn,np.percentile(r,h),np.percentile(r,l)) for h,l in ((99,90),(99,75),(95,75),(95,50),(90,50),(99,50))},(B[:6]).round(2)
if __name__=="__main__":
    for by in ('games',5):
        print('=== percentiles by',by)
        for n,(d,s) in sets.items():
            kn,G,B=analyse(d,s,by if 'estab' not in n and s==0 or by=='games' else 3); m=(d.ra>=kn[2])&(d.rb>=kn[2])
            print(n,len(d),'top10 games',m.sum(),'cutoffs 50/25/10/5/1',kn.round(),'slopes',B); print('    ',' '.join(f'{k}:{v[0]:.2f}±{v[1]:.2f}' for k,v in G.items()))
