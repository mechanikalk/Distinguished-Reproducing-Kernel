from pathlib import Path
import os,subprocess,json,hashlib
p=Path('/private/tmp/CH2CommutatorIntegration');r=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
env=dict(os.environ,LEAN_PATH=(p/'LEAN_PATH').read_text())
with (p/'audit.log').open('w') as f:
 c=subprocess.run(['lean','-j1','-DwarningAsError=true','-R',str(p),str(p/'Audit.lean')],cwd=r,env=env,stdout=f,stderr=subprocess.STDOUT)
print((p/'audit.log').read_text()); print('AUDIT EXIT',c.returncode)
(p/'audit-status.json').write_text(json.dumps({'exit_code':c.returncode,'source_sha256':hashlib.sha256((r/'Concise/CommutatorSpread.lean').read_bytes()).hexdigest()},indent=2))
raise SystemExit(c.returncode)
