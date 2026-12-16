from pathlib import Path
import json,os,subprocess,time,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-construction-validity';D=Q/'audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
pins=read(D/'source-inputs.json')
for key in ['sources','artifacts']:
 for rel,h in pins[key].items():assert sha(R/rel)==h,(key,rel)
frozen=read(Q/'frozen/manifest.json')
for rel,record in frozen['files'].items():
 assert sha(Q/'frozen'/rel)==record['sha256'];assert sha(Q/'candidate'/rel)==record['sha256']
baseline=read(Q/'status.json')['baseline_source_sha256'];assert all(sha(R/rel)==h for rel,h in baseline.items())
inputs={'candidate':pins,'frozen_manifest_sha256':sha(Q/'frozen/manifest.json'),
 'baseline_sources':baseline,'audit_source_sha256':sha(D/'Audit.lean'),'route_specs_sha256':sha(D/'route-specs.json'),
 'source_headers_sha256':sha(D/'source-headers.json'),'lean_path_sha256':sha(Q/'LEAN_PATH')}
(D/'run-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
env=dict(os.environ,LEAN_PATH=(Q/'LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:proc=subprocess.run(cmd,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT)
for key in ['sources','artifacts']:
 for rel,h in pins[key].items():assert sha(R/rel)==h,(key,rel)
assert all(sha(R/rel)==h for rel,h in baseline.items())
assert sha(D/'Audit.lean')==inputs['audit_source_sha256']
result={'returncode':proc.returncode,'elapsed_seconds':time.monotonic()-start,'command':cmd,
 'inputs_sha256':sha(D/'run-inputs.json'),'candidate_sources_and_artifacts_unchanged':True,
 'baseline111_sources_unchanged':True,'audit_source_sha256':sha(D/'Audit.lean')}
(D/'Audit-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
print((D/'Audit.log').read_text()[-6500:]);raise SystemExit(proc.returncode)
