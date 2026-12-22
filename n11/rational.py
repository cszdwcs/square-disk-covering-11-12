"""Rational contraction test for the symmetric reduced problem. No external modules."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import itertools
Q=F(1,2);O=F(0)
# An integer denotes an unknown coordinate, a Fraction a constant.
A,B,C,D=(0,1),(2,3),(4,Q),(Q,Q)
S,T,M,P=(5,O),(O,6),(Q,O),(7,8)
edges=[(A,S),(B,S),(A,T),(C,T),(B,M),(B,P),(C,P),(D,P)]
def eval_system(x):
 f=[F(0)]*18
 J=[[F(0)]*18 for i in range(18)]
 f[9]=F(1)
 for i,(p,q) in enumerate(edges,10):
  f[i]=-x[9];f[9]-=x[i];J[i][9]=J[9][i]=F(-1)
  for a,b in zip(p,q):
   u=(x[a] if type(a)==int else a)-(x[b] if type(b)==int else b)
   f[i]+=u*u
   for j,s in [(a,1),(b,-1)]:
    if type(j)!=int:continue
    f[j]+=2*s*u*x[i];J[i][j]+=2*s*u;J[j][i]+=2*s*u
    for k,t in [(a,1),(b,-1)]:
     if type(k)==int:J[j][k]+=2*s*t*x[i]
 return f,J
def inv(A):
 n=len(A);m=[r+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
 for i in range(n):
  k=next(j for j in range(i,n) if m[j][i])
  m[i],m[k]=m[k],m[i]
  m[i]=[a/m[i][i] for a in m[i]]
  for j in range(n):
   if j!=i and m[j][i]:m[j]=[a-m[j][i]*b for a,b in zip(m[j],m[i])]
 return [r[n:] for r in m]
def checkroot():
 x=list(map(F,Path('root.txt').read_text().splitlines()))
 e=F(1,10**40)
 assert len(x)==18 and min(x)>e and max(x)<1-e and min(x[10:])>F('.088')+e
 f,J=eval_system(x);K=inv(J)
 err=max(abs(sum(a*b for a,b in zip(row,f))) for row in K)
 norm=max(sum(map(abs,row)) for row in K)
 assert err<e/4 and norm*200*e<F(1,4)
 r=x[9]
 assert F('.21251601649318384587012283980984442377')**2<r-e<r+e<F('.21251601649318384587012283980984442378')**2
 # Piecewise cover in the lower-left quarter, with additional slack vertices.
 def point(p):return tuple(x[i] if type(i)==int else i for i in p)
 H=(F('.247'),F('.322'));V=(Q,F('.301'));W=(F('.331'),Q);Y=(O,Q)
 for c,nodes in [(A,[H]),(B,[H,V]),(C,[H,W,Y]),(D,[W,V,D])]:
  for v in nodes:assert sum((a-b)**2 for a,b in zip(point(c),point(v)))+20*e<r
 # fixed coordinate order guarantees the four enumerated paths along the boundary
 assert e<x[5]<Q-e and e<x[6]<Q-e
 # uniqueness of selected centered pattern up to 90 degrees and labeling
 assert e<x[0] and x[0]+2*e<x[4] and x[4]+2*e<x[2]<Q-e and e<x[3] and x[3]+2*e<x[1]<Q-e
 assert F('.21251650')**2-r-e>F('0.0000002')
 print('rational root check OK; inverse norm <',int(norm)+1,'; residual ratio < 1/4')
if __name__=='__main__':checkroot()
