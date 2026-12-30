import zstandard,re,pandas as pd,os,mmap
from multiprocessing import Pool
F='li/a.zst'
def f(r):
    a,b=r
    with open(F,'rb') as h: h.seek(a); d=h.read(b-a)
    try: t=zstandard.ZstdDecompressor().decompressobj().decompress(d)
    except Exception: return []
    o=[]
    for g in t.split(b'[Event "')[1:]:
        h=g[:g.find(b'\n\n')].decode('utf8','ignore'); T=dict(re.findall(r'^\[(\w+) "(.*?)"\]',h,re.M)); ev=h[:h.find('"')]
        if T.get('WhiteTitle')=='BOT' or T.get('BlackTitle')=='BOT': continue
        try: o.append((ev.replace('Rated ',''),T['White'].lower(),T['Black'].lower(),{'1-0':1.,'0-1':0.,'1/2-1/2':.5}[T['Result']],int(T['WhiteElo']),int(T['BlackElo']),T['UTCDate'][-2:]+T['UTCTime'],T['TimeControl'],T.get('Termination'),int(T['WhiteRatingDiff']),int(T['BlackRatingDiff'])))
        except (KeyError,ValueError): pass
    return o
if __name__=="__main__":
    c=[];i=-1
    with open(F,'rb') as h:
        m=mmap.mmap(h.fileno(),0,access=mmap.ACCESS_READ)
        while (i:=m.find(b'\x28\xb5\x2f\xfd',i+1))>=0: c.append(i)
    J=list(zip(c,c[1:]))
    with Pool(4) as p: R=[pd.DataFrame(x) for x in p.imap(f,J) if x]
    D=pd.concat(R); D.columns='ev a b y ra rb t tc term da db'.split(); D.to_pickle('li.pkl')
    print(len(J),len(D),D.t.min(),D.t.max()); print(D.ev.str.replace(r'https\S+','',regex=True).value_counts().head(14))
