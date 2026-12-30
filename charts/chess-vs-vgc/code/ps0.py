from core import *

D=pd.read_pickle('ps.pkl'); D=D[D.rated&(D.a!=D.b)&((D.w==D.a)|(D.w==D.b))].drop_duplicates('id'); D['y']=(D.w==D.a)*1.
D['ra']=pd.to_numeric(D.ra); D['rb']=pd.to_numeric(D.rb); D=D.dropna(subset=['ra','rb'])
