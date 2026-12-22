import sys
from pathlib import Path
from os import chdir
if not __debug__:raise RuntimeError('Assertions are required. Do not use -O.')
chdir(Path(__file__).resolve().parent)
from rational import checkroot
import audit
def survivor():
 # Inspect the labeling of the surviving contact graph against the four reflected motifs.
 line=Path('graphs.txt').read_text().splitlines()[5649]
 _,s=line.split()
 F=[frozenset(s[i:i+3]) for i in range(0,72,3)]
 assert len(set(F))==24
 active=set()
 for a,b,c,xside,yside in ['AFELM','BGHNM','CIHNO','DJELO']:
  for v in (a+b+yside,a+c+xside,b+c+'K'):
   assert frozenset(v) in F
   active.add(frozenset(v))
 for v in ('FGM','IJO'):
  assert frozenset(v) in F
  active.add(frozenset(v))
 assert len(active)==14
 for triple in ['ALM','BMN','CNO','DOL','EAF','FGK','GBH','HCI','IJK','JDE']:
  assert frozenset(triple) in F
 print('survivor incidence and symmetry labels OK')
if __name__=='__main__':
 checkroot()
 audit.run()
 survivor()
 print('PASS: input enumeration, all integer exclusions, survivor and candidate root')
