from pathlib import Path
import sys, subprocess
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
for n in (11,12):
    subprocess.run([sys.executable,'-I','-B','-c',
                    'import sys,runpy;sys.path.insert(0,".");runpy.run_path("run.py",run_name="__main__")'],
                   cwd=Path(__file__).resolve().parent / f'n{n}',check=True)
