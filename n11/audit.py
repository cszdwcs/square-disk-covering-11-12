"""Independent checker: insert spare boundary sites; triangulate each component via all fans at a boundary vertex."""
from itertools import product,permutations,combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from verify import check
def norm(rows):
 def key(B):
  m={};R=[]
  for i,b in enumerate(B):
   R.extend(m.setdefault(x,4+len(m)) for x in b)
   R.append(i)
  return tuple(R)
 return min(key(r[i:]+r[:i]) for r in (rows,[b[::-1] for b in rows[::-1]]) for i in range(4))
def words():
 R=set()
 def add(rows,x):
  R.add(norm(rows))
  if x==6:return
  for a in range(4):
   for j in range(len(rows[a])+1):
    L=[r.copy() for r in rows];L[a].insert(j,x)
    add(L,x+1)
    b=(a+1)%4
    for k in range(len(rows[b])+1):
     M=[r.copy() for r in L];M[b].insert(k,x);add(M,x+1)
 add([[i] for i in range(4)],4)
 for W in R:
  reps=[a for a in set(W) if W.count(a)==2]
  if any(W[W.index(a)+1:len(W)-1-W[::-1].index(a)].count(b)==1 for a,b in combinations(reps,2)):continue
  yield W
def blocks(W):
 # split along last double occurrence
 for j in range(len(W)-1,-1,-1):
  if W[j] in W[:j]:
   i=W.index(W[j])
   return blocks(W[i+1:j+1])+blocks(W[j+1:]+W[:i+1])
 return [W]
def canon(faces,n):
 def sign(Q):
  return tuple(sorted(tuple(sorted(Q[x] for x in f)) for f in faces))
 return min(sign(list(range(n))+list(U)+[11,12,13,14]) for U in permutations(range(n,11)))
def make(W):
 sides=[set() for i in range(11)]
 out=[];side=0
 for i,b in enumerate(W):
  a=W[i-1];sides[a].add(side);sides[b].add(side)
  out.append((a,b,11+side))
  if b<4:
   out.append((b,11+side,11+(side+1)%4));side+=1
 n=max(W)+1
 ok=[[all((x+2)%4 not in b for x in a) for a in sides] for b in sides]
 @lru_cache(None)
 def fill(P,t,start):
  if len(P)==2:return ((),) if not t else ()
  if any(not ok[x][P[j-1]] for j,x in enumerate(P)):return ()
  v=P[0];m=len(P)
  choices=[i for i in range(2,m-1) if ok[v][P[i]]]
  ans=[]
  for mask in range(1<<len(choices)):
   chain=[1]+[i for j,i in enumerate(choices) if mask>>j&1]+[m-1]
   gaps=list(zip(chain,chain[1:]))
   # Each gap gets internal neighbors of v and free vertices behind that fan.
   for parts in alloc(2*len(gaps),t):
    res=[()];idx=start
    for j,(l,r) in enumerate(gaps):
     h,k=parts[2*j:2*j+2]
     mid=tuple(range(idx,idx+h));idx+=h
     arc=(P[l],)+mid+(P[r],)
     rest=P[l:r+1]+mid[::-1]
     if len(rest)==2 and not ok[P[l]][P[r]]:res=[];break
     front=tuple((v,a,b) for a,b in zip(arc,arc[1:]))
     # fresh interior labels start at idx
     sub=fill(rest,k,idx)
     res=[a+front+b for a in res for b in sub];idx+=k
     if not res:break
    ans.extend(res)
  return tuple(ans)
 ps=blocks(W)
 for t in alloc(len(ps),11-n):
  A=[tuple(out)];idx=n
  for Q,h in zip(ps,t):
   F=fill(Q,h,idx);idx+=h
   A=[x+y for x in A for y in F]
  for faces in A:yield canon(faces,n)
@lru_cache(None)
def alloc(d,t):
 if d==1:return ((t,),)
 return tuple((i,)+p for i in range(t+1) for p in alloc(d-1,t-i))
def run():
 W=list(words())
 rows=[list(map(int,s.split())) for s in Path('words.txt').read_text().splitlines()]
 ordered=[tuple(v[1:v[0]+1]) for v in rows]
 assert set(W)==set(ordered) and len(ordered)==len(W)
 G=[set() for _ in W]
 for row in Path('graphs.txt').read_text().splitlines():
  i,s=row.split();i=int(i)-1
  tags=[ord(x)-65 for x in s]
  G[i].add(canon([tags[j:j+3] for j in range(0,72,3)],max(ordered[i])+1))
 for i,w in enumerate(ordered):
  H=set(make(w))
  print(i+1,len(H),len(G[i]),len(H-G[i]),len(G[i]-H),flush=True)
  assert H==G[i]
 print('ALL',sum(map(len,G)))
 check()
if __name__=='__main__':run()
