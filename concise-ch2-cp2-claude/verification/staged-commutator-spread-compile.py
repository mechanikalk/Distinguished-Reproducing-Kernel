from pathlib import Path
import os,subprocess,json,hashlib
p=Path('/private/tmp/CH2NextProjectorSource')
s=p/'Concise/CommutatorSpreadDraft.lean'
env=dict(os.environ,LEAN_PATH=(p/'LEAN_PATH').read_text())
with (p/'compile.log').open('w') as f:
 c=subprocess.run(['lean','-j1','-DwarningAsError=true','-R',str(p),'-o',str(p/'Concise/CommutatorSpreadDraft.olean'),str(s)],cwd='/Users/socrates/projects/physics/fpl/concise-ch2-cp2',env=env,stdout=f,stderr=subprocess.STDOUT)
print((p/'compile.log').read_text()); print('EXIT',c.returncode)
(p/'compile-status.json').write_text(json.dumps({'exit_code':c.returncode,'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest()},indent=2))
raise SystemExit(c.returncode)
