from pathlib import Path
import hashlib,json,os,subprocess,time
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();inputs=json.loads((D/'audit-inputs.json').read_text());compile_result=json.loads((D/'compile-3-result.json').read_text())
assert compile_result['exit_code']==0
for field,name in [('source_sha256','PhaseAmbiguity.lean'),('artifact_sha256','PhaseAmbiguity.olean'),('audit_source_sha256','Audit.lean')]:assert inputs[field]==sha(D/name)
i=1
while (D/f'audit-{i}-result.json').exists():i+=1
(D/f'Audit-attempt-{i}.lean').write_bytes((D/'Audit.lean').read_bytes())
env=dict(os.environ);env['LEAN_PATH']=compile_result['lean_path'];env['LEAN_NUM_THREADS']='4'
command=[compile_result['command'][0],'-DwarningAsError=true',str(D/'Audit.lean')];t=time.monotonic()
with (D/f'audit-{i}.log').open('w') as log:r=subprocess.run(command,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT)
for field,name in [('source_sha256','PhaseAmbiguity.lean'),('artifact_sha256','PhaseAmbiguity.olean'),('audit_source_sha256','Audit.lean')]:assert inputs[field]==sha(D/name)
out={'exit_code':r.returncode,'seconds':time.monotonic()-t,'command':command,'inputs_sha256':sha(D/'audit-inputs.json'),'source_and_artifact_unchanged':True,'main_report_sha256':sha(R/'verification/concise-audit.json')}
(D/f'audit-{i}-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2));print((D/f'audit-{i}.log').read_text())
