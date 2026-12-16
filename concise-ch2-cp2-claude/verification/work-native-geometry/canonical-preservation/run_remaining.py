from pathlib import Path
import json,hashlib,os,subprocess,time
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pins=json.loads((D/'inputs.json').read_text())['files'];pins[str((D/'run_remaining.py').relative_to(R))]=sha(D/'run_remaining.py')
for p,h in pins.items():assert sha(R/p)==h,p
(D/'remaining-inputs.json').write_text(json.dumps({'files':pins},indent=2)+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'membership-Compare.lean')]
start=time.monotonic()
with (D/'membership-Compare.log').open('w') as log:proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(Q/'CANONICAL_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for p,h in pins.items():assert sha(R/p)==h,p
result={'branch':'membership','exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':command,'inputs_sha256':sha(D/'remaining-inputs.json'),'bound_sources_artifacts_unchanged':True}
(D/'membership-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));print((D/'membership-Compare.log').read_text()[-5000:]);raise SystemExit(proc.returncode)
