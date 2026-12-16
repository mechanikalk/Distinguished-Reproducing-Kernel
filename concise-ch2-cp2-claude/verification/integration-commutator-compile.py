from pathlib import Path
import os,subprocess,json,hashlib
p=Path('/private/tmp/CH2CommutatorIntegration');r=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
s=r/'Concise/CommutatorSpread.lean';env=dict(os.environ,LEAN_PATH=(p/'LEAN_PATH').read_text())
with (p/'compile.log').open('w') as f:
 c=subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(p/'Concise/CommutatorSpread.olean'),str(s)],cwd=r,env=env,stdout=f,stderr=subprocess.STDOUT)
print((p/'compile.log').read_text()); print('COMPILE EXIT',c.returncode)
(p/'compile-status.json').write_text(json.dumps({'exit_code':c.returncode,'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest()},indent=2))
raise SystemExit(c.returncode)
