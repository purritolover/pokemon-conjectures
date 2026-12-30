"""Reads tournaments (upper triangle, 0/1) on n vertices and prints those whose optimal
strategy uses every vertex. Exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations
import sys
def kernel(A,s):
    k=len(s);m=[[F(A[i][j]) for j in s] for i in s];piv=[];r=0
    for c in range(k):
        b=next((i for i in range(r,k) if m[i][c]!=0),None)
        if b is None: continue
        m[r],m[b]=m[b],m[r];p=m[r][c];m[r]=[x/p for x in m[r]]
        for i in range(k):
            if i!=r and m[i][c]!=0:
                f=m[i][c];m[i]=[x-f*y for x,y in zip(m[i],m[r])]
        piv.append(c);r+=1
    fr=[c for c in range(k) if c not in piv]
    assert len(fr)==1
    w=[F(0)]*k;w[fr[0]]=F(1)
    for i,c in enumerate(piv):w[c]=-m[i][fr[0]]
    if min(w)<=0:return None
    t=sum(w);return [x/t for x in w]
def mk(n,bits):
    A=[[0]*n for _ in range(n)]
    for (i,j),b in zip(combinations(range(n),2),bits):A[i][j]=1 if b else -1;A[j][i]=-A[i][j]
    return A
n = int(sys.argv[1]); count = 0
for line in sys.stdin:
    line = line.strip(); w = kernel(mk(n, [int(x) for x in line]), range(n))
    if w:
        count += 1; print(line, [str(x) for x in w])
print("teams:", n, "healthy and fragile:", count)
