import requests,time,json,os
S=requests.Session(); B="https://play.limitlesstcg.com/api/tournaments"
def get(u,**p):
    while True:
        r=S.get(u,params=p,timeout=40); time.sleep(6.2)
        if r.status_code==200: return r.json()
        print(r.status_code,u,flush=True); time.sleep(60)
T=[]
for pg in range(1,9):
    x=get(B,game="VGC",limit=200,page=pg); T+=x
    if not x: break
json.dump(T,open("lim/list.json","w"))
E_=sorted([t for t in T if t['players']>=48],key=lambda t:-t['players'])
print(len(T),len(E_),T[-1]['date'],flush=True)
for t in E_[:260]:
    f=f"lim/{t['id']}.json"
    if not os.path.exists(f): json.dump(get(f"{B}/{t['id']}/pairings"),open(f,"w"))
print("done",flush=True)
