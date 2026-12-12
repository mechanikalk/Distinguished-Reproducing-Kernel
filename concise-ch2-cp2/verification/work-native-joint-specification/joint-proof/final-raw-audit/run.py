from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;F=D/'imports';J=D.parent;L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'inputs.json').exists()
prep=read(D/'preparation.json')
files=[p for p in F.rglob('*') if p.is_file()]+[D/'Audit.lean',D/'run.py',D/'preparation.json',L/'bin/lean']
files+=list((L/'lib/lean').rglob('*.olean'))
files+=list((D/'source-builds').rglob('inputs.json'))+list((D/'source-builds').rglob('result.json'))
files += [Path(prep['source_cohort_path'])]
pins={str(p):sha(p) for p in files};lp=str(F);cmd=[str(L/'bin/lean'),'-DwarningAsError=true',str(D/'Audit.lean')]
inputs={'files':pins,'command':cmd,'LEAN_PATH':lp,'modules':prep['modules'],'scope':'Fresh all-owned builtin/memo axioms and full TYPE/BODY closure for the four fixed complete-joint raw certificate modules. Restricted physical source/artifact forest and Lean toolchain library only; no Mathlib/Drk paths. AX sets are measured, not presumed empty.'};(D/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
start=time.monotonic()
with (D/'output.log').open('x') as log:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items());origins_unchanged=all(sha(Path(r['path']))==r['sha256'] for r in prep['source_origins'].values());resolved=[];missing=[]
if (D/'imported-modules.json').exists():
 for m in read(D/'imported-modules.json'):
  rel=Path(m.replace('.','/')+'.olean');hit=next((p for p in [F/rel,L/'lib/lean'/rel] if p.exists()),None)
  if hit is None or str(hit) not in pins:missing.append({'module':m,'resolved':str(hit)})
  else:resolved.append({'module':m,'artifact':str(hit),'sha256':pins[str(hit)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n')
result={'status':'passed' if p.returncode==0 and unchanged and origins_unchanged and not missing else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'inputs.json'),'command':cmd,'bound_files_unchanged':unchanged,'original_sources_artifacts_unchanged':origins_unchanged,'all_imported_primary_artifacts_bound':not missing,'actual_imported_modules':len(resolved),'mathlib_or_drk_modules':[r['module'] for r in resolved if r['module'].startswith(('Mathlib','Drk'))]}
(D/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);print((D/'output.log').read_text()[-8000:],flush=True);sys.exit(0 if result['status']=='passed' else 1)
