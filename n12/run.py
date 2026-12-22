from pathlib import Path
import os,sys
if not __debug__:raise RuntimeError('do not disable assertions')
os.chdir(Path(__file__).resolve().parent)
import paths,certify,audit,checkints
certify.check()
paths.check()
audit.run()
checkints.audit(12,Path('.'))
print('PASS: n=12 all discrete checks, rational root and witness incidences')
