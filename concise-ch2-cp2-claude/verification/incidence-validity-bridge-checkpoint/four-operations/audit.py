from pathlib import Path
import os,subprocess,json,time
P=Path(__file__).resolve().parent;Q=P.parent
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(P/'Audit.lean')]
env=dict(os.environ,LEAN_PATH=(Q/'CONCISE_LEAN_PATH').read_text().strip(),LEAN_SRC_PATH='',LEAN_NUM_THREADS='4')
start=time.time()
with (P/'Audit.log').open('w') as f:r=subprocess.run(command,cwd=P,env=env,stdout=f,stderr=subprocess.STDOUT)
(P/'Audit-result.json').write_text(json.dumps({'command':command,'returncode':r.returncode,'elapsed_seconds':time.time()-start},indent=2)+'\n')
print((P/'Audit.log').read_text());print('exit',r.returncode);raise SystemExit(r.returncode)
