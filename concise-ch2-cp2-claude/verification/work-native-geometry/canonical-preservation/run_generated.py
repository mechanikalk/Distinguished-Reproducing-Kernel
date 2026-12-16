from pathlib import Path
import json,hashlib,os,subprocess,time
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pins=json.loads((D/'inputs.json').read_text())['files']
for p in [D/'run_generated.py',*sorted(D.glob('*-Generated.lean'))]:pins[str(p.relative_to(R))]=sha(p)
for p,h in pins.items():assert sha(R/p)==h,p
(D/'generated-inputs.json').write_text(json.dumps({'files':pins},indent=2)+'\n')
for branch in ['semantics','membership']:
 command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/(branch+'-Generated.lean'))]
 start=time.monotonic()
 with (D/(branch+'-Generated.log')).open('w') as log:proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(Q/'CANONICAL_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
 for p,h in pins.items():assert sha(R/p)==h,p
 result={'branch':branch,'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':command,'inputs_sha256':sha(D/'generated-inputs.json'),'bound_sources_artifacts_unchanged':True}
 (D/(branch+'-generated-result.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);print((D/(branch+'-Generated.log')).read_text()[-5000:],flush=True)
 if proc.returncode:raise SystemExit(proc.returncode)
