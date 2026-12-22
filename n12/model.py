from fractions import Fraction as F
from pathlib import Path
# coordinates A B E F G K, sides AF FG GB EA DE, internal KAF EKJ JKL, R
def forms():
 c={name:[(2*i+j,1,0) for j in range(2)] for i,name in enumerate('ABEFGK')}
 def rev(p):return [(i,-a,1-b) for i,a,b in p]
 for a,b in zip('ABEFGK','CDHIJL'):c[b]=rev(c[a])
 v={'AMN':[(0,0,0)]*2}
 for j,name in enumerate(['AFN','FGN','GBN','EAM','DEM']):
  q=[(12+j,1,0),(0,0,0)]
  v[name]=q if j<3 else q[::-1]
 for i,name in enumerate(['KAF','EKJ','JKL']):v[name]=[(17+2*i+j,1,0) for j in range(2)]
 return c,v
c,v=forms()
labels=[(name,a) for name in v for a in name if a in c]
edges=[list(zip(c[a],v[name])) for name,a in labels]
n=24+len(edges)
def system(z,num):
 f=[num(0)]*n;J=[[num(0)]*n for i in range(n)]
 f[23]=num(1)
 for i,edge in enumerate(edges,24):
  f[i]=-z[23];f[23]-=z[i];J[23][i]=J[i][23]=num(-1)
  for (j,a,b),(k,s,t) in edge:
   d=a*z[j]+b-s*z[k]-t
   f[i]+=d*d
   for a1,q in [(j,a),(k,-s)]:
    f[a1]+=2*q*d*z[i];J[a1][i]+=2*q*d;J[i][a1]+=2*q*d
    for a2,h in [(j,a),(k,-s)]:J[a1][a2]+=2*q*h*z[i]
 return f,J
