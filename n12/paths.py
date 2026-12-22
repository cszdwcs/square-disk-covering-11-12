from model import *
from certify import flip
from collections import Counter
def key(s):return ''.join(sorted(s))
def check():
 x=list(map(F,Path('root.txt').read_text().splitlines()))
 def ev(A):return tuple(a*x[i]+b for i,a,b in A)
 C={name:ev(u) for name,u in c.items()}
 # The code of a witness is unordered. Counterclockwise paths for six disks; the others are half-turn copies.
 cycles={'A':'AMN AFN KAF EAK EAM','B':'GBN BNO BHO GBH',
 'E':'EAM EAK EKJ JDE DEM','F':'AFN FGN FGK KAF',
 'G':'FGN GBN GBH HLG GLK FGK','K':'KAF FGK GLK JKL EKJ EAK'}
 cycles.update({flip(a):flip(s) for a,s in list(cycles.items())})
 dirs=Counter();inc=Counter()
 for a,s in cycles.items():
  path=list(map(key,s.split()))
  for j,vv in enumerate(path):
   assert a in vv
   inc[vv]+=1;dirs[path[j-1],vv]+=1
 assert all(inc[t]==len(set(t)&set(C)) for t in inc)
 assert len(inc)==26
 border='AMN AFN FGN GBN BNO BHO HCO COP CIP IJP JDP DPM DEM EAM'
 chain=list(map(key,border.split()))
 outer=Counter((chain[i-1],v) for i,v in enumerate(chain))
 assert dirs-Counter({(b,a):v for (a,b),v in dirs.items()})==outer
 graph={}
 for name,i in labels:
  for tag,node in [(name,i),(flip(name),flip(i))]:
   graph.setdefault(tag,set()).add(node);graph.setdefault(node,set()).add(tag)
 seen={'A'}
 for _ in range(40):seen.update(set.union(*(graph[z] for z in seen)))
 assert seen==set(graph) and len(graph)==30
 assert graph['B']=={'GBN','BHO'} and graph['D']=={'DEM','JDP'}
 assert not any(t in v for t in ('BNO','DPM'))
 print('upper winding paths cancel; 30-node positive energy network connected')
if __name__=='__main__':check()
