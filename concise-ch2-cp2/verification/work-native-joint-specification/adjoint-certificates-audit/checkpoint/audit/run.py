from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;J=D.parent;C=J/'certificates';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'inputs.json').exists();cohort=read(C/'adjoint-finite-source-cohort.json');files={};res=read(D/'resolved-import-artifacts.json');assert not res['missing'] and not res['mismatch']
for row in res['rows']:
 p=Path(row['artifact']);assert sha(p)==row['sha256']==row['final_build_provenance_sha256'];files[str(p)]=sha(p)
 for q in [Path(str(p)+'.private'),Path(str(p)+'.server')]:
  if q.is_file():files[str(q)]=sha(q)
 if p.is_relative_to(J) and p.with_suffix('.lean').is_file():files[str(p.with_suffix('.lean'))]=sha(p.with_suffix('.lean'))
for row in cohort['modules']:
 for k in ['source','artifact','build_result','lean_path']:
  p=Path(row[k]);assert sha(p)==row[k+'_sha256'];files[str(p)]=sha(p)
 b=Path(row['build_result']).parent
 for p in sorted(b.iterdir()):
  if p.is_file():files[str(p)]=sha(p)
for n in ['run.py','Audit.lean','Imports.lean','probe-inputs.json','probe-result.json','probe-imported-modules.json','probe.log','resolved-import-artifacts.json']:files[str(D/n)]=sha(D/n)
files[str(C/'adjoint-finite-source-cohort.json')]=sha(C/'adjoint-finite-source-cohort.json')
lp=(C/'finite-adjoint-concrete-build-1/LEAN_PATH').read_text().strip();cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')]
inputs={'files':files,'command':cmd,'LEAN_PATH':lp,'actual_imports':len(res['rows']),'scope':'Nine exact compiled adjoint/finite certificate and generic builder module owners. Actual imported artifacts are independently resolved and match final strict-build provenance; all module artifacts and companions are pinned before and after. Fresh builtin/memo axiom queries, complete TYPE/BODY graph and bounded expression fingerprints; no old-body preservation claim.'};(D/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n');start=time.monotonic()
with (D/'output.log').open('x') as log:p=subprocess.run(cmd,cwd=C,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(k))==h for k,h in files.items());actual=read(D/'imported-modules.json') if (D/'imported-modules.json').exists() else [];same_imports=actual==read(D/'probe-imported-modules.json')
r={'status':'passed' if p.returncode==0 and unchanged and same_imports else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'inputs.json'),'command':cmd,'bound_sources_artifacts_unchanged':unchanged,'all_actual_import_artifacts_bound':same_imports,'imported_modules':len(actual)};(D/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);print((D/'output.log').read_text()[-8000:],flush=True);sys.exit(0 if r['status']=='passed' else 1)
