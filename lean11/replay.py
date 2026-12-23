from pathlib import Path
import os,re,sys,subprocess as sp,concurrent.futures as cf
root=Path(__file__).resolve().parent
os.chdir(root)
files={}
def collect(name):
 if name in files:return
 p=Path(name+'.lean')
 s=p.read_text(encoding='utf-8-sig')
 if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|trustCompiler)\b',s):raise RuntimeError(name)
 deps=[k.replace('.','/') for k in re.findall(r'^import\s+([\w.]+)',s,re.M) if not k.startswith(('Init.','Mathlib.','Std.','Batteries.')) and k!='Init']
 for k in deps:collect(k)
 files[name]=deps
def prove(name):
 r=sp.run(['lean','-j1','-o',name+'.olean',name+'.lean'],stdout=sp.PIPE,stderr=sp.STDOUT)
 t=r.stdout.decode('utf8')
 if r.returncode or any(s in t for s in ['sorryAx','native_decide','trustCompiler','declaration uses']):
  print(t[:2500],flush=True);raise RuntimeError(name)
 if name in ('Verified','Final11'):print(t,flush=True)
 return name
def replay(entry='Final11'):
 collect(entry)
 os.environ['LEAN_PATH']=str(root)+os.pathsep+os.environ.get('LEAN_PATH','')
 done=set();running={};queue=dict(files)
 workers=int(sys.argv[1]) if len(sys.argv)>1 else 2
 with cf.ThreadPoolExecutor(workers) as pool:
  while queue or running:
   for k,d in list(queue.items()):
    if len(running)>=workers:break
    if all(x in done for x in d):
     del queue[k];running[pool.submit(prove,k)]=k
   if not running:raise RuntimeError(queue)
   for j in cf.wait(running,return_when=cf.FIRST_COMPLETED)[0]:
    del running[j];done.add(j.result())
    if len(done)%10==0:print(len(done),'/',len(files),flush=True)
 print('Checked',entry,len(files))
if __name__=='__main__':replay()
