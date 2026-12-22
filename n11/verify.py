from math import isqrt
from pathlib import Path
def verify(s,w):
 flow=[[0]*2 for _ in range(35)]
 cost=0;i=0
 fixed={}
 for j in range(24):
  for v in s[3*j:3*j+3]:
   k=ord(v)-65
   if k>=11:
    side=k-11
    fixed[11+j,side%2]=side//2
   else:
    u,v=w[i:i+2];i+=2
    flow[k][0]+=u;flow[k][1]+=v
    flow[11+j][0]-=u;flow[11+j][1]-=v
    cost+=1+isqrt(u*u+v*v)
 assert i==len(w) and cost
 gain=sum(f*fixed.get((j,d),int(f<0)) for j,pair in enumerate(flow) for d,f in enumerate(pair))
 assert gain*100000000>21251650*cost,(s,gain/cost)
 return gain/cost
def check():
 G=Path('graphs.txt').read_text().splitlines();D=Path('forces.txt').read_text().splitlines()
 assert len(G)==len(D)==5822
 uns=[];bounds=[]
 for i,(graph,cert) in enumerate(zip(G,D),1):
  _,s=graph.split();j,*w=map(int,cert.split());assert i==j and len(s)==72
  if not w:uns.append((i,s))
  else:bounds.append((verify(s,w),i))
 assert uns==[(5650,'DELEALALMAFMFGMGBMBMNBHNHCNCNOCIOIJOJDODOLEAFFGKFKEKGHGBHHCIIJKJDEEKJKHI')]
 print(len(bounds),min(bounds),uns)
if __name__=='__main__':check()
