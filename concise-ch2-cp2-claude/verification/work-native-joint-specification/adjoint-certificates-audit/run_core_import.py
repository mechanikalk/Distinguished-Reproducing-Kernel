from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();bound=read(D/'inputs.json');files=dict(bound['files'])
for n in ['CoreImports.lean','run_core_import.py']:files[str(D/n)]=sha(D/n)
assert all(sha(Path(k))==h for k,h in files.items());cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'CoreImports.lean')]
i={'files':files,'command':cmd,'LEAN_PATH':bound['LEAN_PATH'],'scope':'No new axiom queries; import-only check for exact pointwise/finite certificate, generic builder and check modules plus Lean inspection tooling.'};(D/'core-import-inputs.json').write_text(json.dumps(i,indent=2)+'\n');start=time.monotonic()
with (D/'core-import.log').open('x') as f:p=subprocess.run(cmd,env={**os.environ,'LEAN_PATH':bound['LEAN_PATH']},stdout=f,stderr=subprocess.STDOUT)
mods=read(D/'core-imported-modules.json') if (D/'core-imported-modules.json').exists() else [];banned=[m for m in mods if m.startswith(('Mathlib','Drk'))];same=all(sha(Path(k))==h for k,h in files.items());assert set(mods)<=set(read(D/'imported-modules.json'))
r={'status':'passed' if p.returncode==0 and same and not banned else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'core-import-inputs.json'),'bound_sources_artifacts_unchanged':same,'imported_module_count':len(mods),'mathlib_drk_imports':banned,'scope':i['scope']};(D/'core-import-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));sys.exit(0 if r['status']=='passed' else 1)
