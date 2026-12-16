from pathlib import Path
import os,subprocess,json,time
P=Path(__file__).resolve().parent;Q=P.parent;C=Q/'concise-candidate'
source=C/'Concise/IncidenceValidity.lean';output=source.with_suffix('.olean')
lean_path=(Q/'CONCISE_LEAN_PATH').read_text().strip()
env=dict(os.environ,LEAN_PATH=lean_path,LEAN_SRC_PATH='',LEAN_NUM_THREADS='4')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(output),str(source)]
start=time.time()
with (P/'IncidenceValidity.log').open('w') as f:r=subprocess.run(command,cwd=C,env=env,stdout=f,stderr=subprocess.STDOUT)
(P/'IncidenceValidity-result.json').write_text(json.dumps({'command':command,'returncode':r.returncode,'elapsed_seconds':time.time()-start,'LEAN_PATH':lean_path},indent=2)+'\n')
print((P/'IncidenceValidity.log').read_text());print('exit',r.returncode);raise SystemExit(r.returncode)
