import os,subprocess,time,json,sys
from pathlib import Path
p=Path(__file__).parent; name=sys.argv[1]; env=os.environ.copy();env['LEAN_PATH']=(p/'CANONICAL_LEAN_PATH').read_text().strip();env['LEAN_NUM_THREADS']='4'
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true']
if '--run' in sys.argv: cmd+=['--run']
if '--emit' in sys.argv: cmd+=['-o',str(p/(name+'.olean'))]
cmd+=[str(p/(name+'.lean'))]
t=time.time()
with (p/(name+'.log')).open('w') as f:r=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,cwd=p)
(p/(name+'-result.json')).write_text(json.dumps(dict(command=cmd,returncode=r.returncode,elapsed_seconds=time.time()-t),indent=2)); print((p/(name+'.log')).read_text());print('exit',r.returncode)
