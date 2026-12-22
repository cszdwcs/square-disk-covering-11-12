import contextlib,gzip
def forces(path):
 for j in range(4):
  with gzip.open(path/f'forces-{j}.txt.gz','rt',encoding='ascii') as f:
   yield from f
from pathlib import Path
from functools import lru_cache
from itertools import product
from collections import Counter
from math import isqrt
import sys

@lru_cache(None)
def t(p,k):
 if p==2:return int(not k)
 # root triangle vertex on boundary or interior; forbid a duplicate root edge
 c=sum(t(i,j)*t(p+1-i,k-j) for i in range(2,p) for j in range(k+1))
 if k:c+=t(p+1,k-1)-sum(t(3,j)*t(p,k-1-j) for j in range(k))
 return c
def expected(p,k):
 if len(p)==1:return t(p[0],k)
 return sum(t(p[0],i)*expected(p[1:],k-i) for i in range(k+1))
def audit(n,path):
 words=[];total=0
 for row in (path/'words.txt').read_text().splitlines():
  z=list(map(int,row.split()));w=z[1:1+z[0]];j=z[0]+2;p=[]
  while j<len(z):p.append(z[j]);j+=1+z[j]
  assert j==len(z) and len(p)==z[z[0]+1]
  words.append(expected(p,n-1-max(w)))
 total=sum(words)
 print('unscreened counts',n,len(words),total)
 if n==11:assert words==[int(l.split()[1]) for l in (path/'area.log').read_text().splitlines()]
 # direct test incidence multiplicities in triangulated disk with 4 exterior vertices
 compressed=[];weak=(1,);c=0;opened=[]
 with (path/'graphs.txt').open() as f,contextlib.nullcontext(forces(path)) as g:
  for i,(s,z) in enumerate(zip(f,g,strict=True),1):
   sig=s.split()[1];v=[ord(a)-65 for a in sig]; assert len(v)==6*n+6 and set(v)==set(range(n+4))
   edges=Counter()
   for j in range(0,len(v),3):
    u,b,d=v[j:j+3];assert len({u,b,d})==3
    for x,y in ((u,b),(b,d),(d,u)):edges[min(x,y),max(x,y)]+=1
   rim={tuple(sorted((n+d,n+(d+1)%4))) for d in range(4)}
   assert {a for a,b in edges.items() if b==1}==rim and max(edges.values())==2
   j,*w=map(int,z.split());assert j==i
   if not w:opened.append(i);continue
   # support lower bound on center coords and face coords separately
   cost=0;pay=0;coeff=[[0,0] for _ in range(n)]
   for j in range(0,len(v),3):
    face=[0,0];fix={}
    for k in v[j:j+3]:
     if k>=n:fix[(k-n)%2]=(k-n)//2;continue
     a,b=w[:2];del w[:2]
     cost+=isqrt(a*a+b*b)+1
     coeff[k][0]+=a;coeff[k][1]+=b
     face[0]+=a;face[1]+=b
    for k in range(2):pay-=face[k]*fix.get(k,int(face[k]>0))
   assert not w
   pay+=sum(min(0,u)+min(0,v) for u,v in coeff)
   assert pay*10**8>cost*({11:21251650,12:20227589}[n])
   assert pay*10**8>cost*20227630
   weak=min(weak,(pay/cost,i,pay,cost));c+=1
 assert opened==[73250,74683] and c==79960 and total==2522961
 print('certs, min, open',c,weak,opened[:40],len(opened))
