from model import *
from math import isqrt
def triples(s):
 return {''.join(sorted(s[j:j+3])) for j in range(0,len(s),3)}
def flip(x):return x.translate(str.maketrans('ABCDEFGHIJKLMNOP','CDABHIJEFGLKOPMN'))
def mirror(x):return x.translate(str.maketrans('ABCDEFGHIJKLMNOP','BADC HGFEJIKLONMP'.replace(' ','')))
def check():
 z=list(map(F,Path('root.txt').read_text().splitlines()))
 eps=F(1,10**48)
 assert len(z)==44 and min(z)>eps and max(z)<1-eps and min(z[24:])>F('.021')+eps
 f,J=system(z,F)
 K=[[F(int(x),10**45) for x in row.split()] for row in Path('K.txt').read_text().splitlines()]
 assert len(K)==44 and all(len(q)==44 for q in K)
 def dot(u,v):return sum(x*y for x,y in zip(u,v) if x and y)
 assert max(abs(dot(row,f)) for row in K)<eps/4
 norm=max(sum(map(abs,row)) for row in K)
 err=max(sum(abs(int(i==j)-dot(row,col)) for j,col in enumerate(zip(*J))) for i,row in enumerate(K))
 assert err+norm*1000*eps<F(1,4)
 R=z[23]
 assert F('.202275889208180080377014492978433052963999685')**2<R-eps<R+eps<F('.202275889208180080377014492978433052963999686')**2
 assert F('.20227589')**2-R-eps>F('0.0000000002')
 print('KKT contraction passed',len(z),float(norm),float(err))
 def ev(v):return tuple(a*z[i]+b for i,a,b in v)
 def rot(p):return tuple(1-t for t in p)
 xy={a:ev(p) for a,p in c.items()}
 assert min(sum((x-y)**2 for x,y in zip(a,b)) for a in xy.values() for b in xy.values() if a!=b)>F('.01')
 assert len(set(xy.values()))==12
 rows=[s.split()[1] for s in Path('graphs.txt').read_text().splitlines()]
 a,b=[rows[i-1] for i in [73250,74683]]
 assert triples(mirror(a))==triples(b)
 # all faces have a witness including the 2 implied corners
 P={l:ev(p) for l,p in v.items()}
 P.update({'BNO':(1,0),'EAK':(F('.198'),F('.35')),'FGK':(F('.463'),F('.276')),'JDE':(F('.226'),F('.678'))})
 assert len(P)==13
 for k,p in list(P.items()):P[flip(k)]=rot(p)
 assert len(P)==26 and {''.join(sorted(k)) for k in P}==triples(b)
 for k,p in P.items():
  for tag in k:
   if tag in 'MNOP':
    g=ord(tag)-77;assert p[g%2]==g//2
   else:
    d=sum((x-y)**2 for x,y in zip(xy[tag],p))
    if any(set(k)==set(s) or set(k)==set(flip(s)) for s in ['EAK','FGK','JDE']):assert d+20*eps<R
    else:assert abs(d-R)<20*eps
 # stabilize under half turn only
 for i in range(8):
  def image(p):
   x,y=p
   if i&1:x,y=y,x
   return (1-x if i&2 else x,1-y if i&4 else y)
  if i in (0,6):continue
  assert max(min(max(abs(x-y) for x,y in zip(image(p),q)) for q in xy.values()) for p in xy.values())>F('.001')
 print('survivors equivalent by x reflection; all 26 contacts accounted for')

