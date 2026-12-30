// reads gentourng (upper triangle 0/1) lines; keeps tournaments where every deletion has a winner or dominating 3-cycle; prints them
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){int n=atoi(v[1]);string l;long tot=0,k=0;while(getline(cin,l)){if((int)l.size()<n*(n-1)/2)continue;tot++;unsigned o[16]={};int t=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(l[t++]=='1')o[i]|=1u<<j;else o[j]|=1u<<i;bool ok=1;unsigned all=(1u<<n)-1;
for(int x=0;x<n&&ok;x++){unsigned R=all&~(1u<<x);bool g=0;for(int a=0;a<n&&!g;a++)if(a!=x){if((o[a]&R)==(R&~(1u<<a)))g=1;for(int b=0;b<n&&!g;b++)if(b!=x&&o[a]>>b&1)for(int d=0;d<n&&!g;d++)if(d!=x&&o[b]>>d&1&&o[d]>>a&1){unsigned m=(o[a]&o[b])|(o[a]&o[d])|(o[b]&o[d]);unsigned need=R&~(1u<<a|1u<<b|1u<<d);if((m&need)==need)g=1;}}ok=g;}
if(ok){k++;cout<<l<<"\n";}}cerr<<"n="<<n<<" tournaments "<<tot<<" fragile "<<k<<"\n";}
