import pyarrow.parquet as pq,re,sys,pandas as pd
from multiprocessing import Pool
def f(a):
    n,rg=a; o=[]
    t=pq.ParquetFile(f"ps/p{n}.parquet").read_row_group(rg,columns=['id','log','uploadtime','formatid']).to_pydict()
    for i,l,u,fm in zip(t['id'],t['log'],t['uploadtime'],t['formatid']):
        P=re.findall(r'^\|player\|(p[12])\|([^|\n]+)\|[^|\n]*\|(\d*)',l,re.M); d={}
        for s,nm,r in P: d.setdefault(s,(nm,r))
        w=re.findall(r'^\|win\|(.+)$',l,re.M); tm=re.search(r'^\|t:\|(\d+)',l,re.M)
        if len(d)<2 or not w: continue
        ID=lambda s:re.sub('[^a-z0-9]','',s.lower())
        bo=re.search(r'Game (\d)</strong> of <a href="/([^"]+)"',l)
        o.append((i,fm,int(tm[1]) if tm else u,ID(d['p1'][0]),ID(d['p2'][0]),d['p1'][1],d['p2'][1],ID(w[0]),'\n|rated|' in l,bo[2] if bo else '',int(bo[1]) if bo else 0,l.count('\n|turn|'),'forfeited' in l))
    return o
if __name__=="__main__":
    J=[(n,k) for n in (2,3) for k in range(pq.ParquetFile(f"ps/p{n}.parquet").num_row_groups)]
    with Pool(4) as p: R=[x for y in p.imap_unordered(f,J) for x in y]
    D=pd.DataFrame(R,columns='id fm t a b ra rb w rated series g turns ff'.split()); D.to_pickle('ps.pkl')
    print(len(D)); print(D.groupby(['fm','rated']).agg(n=('t','size'),t0=('t','min'),t1=('t','max'))); print(D.head(3).drop(columns=['a','b','w']))
