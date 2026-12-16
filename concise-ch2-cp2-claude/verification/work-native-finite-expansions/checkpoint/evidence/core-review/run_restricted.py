from pathlib import Path
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent;F=D/'forest';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();inputs=json.loads((D/'restricted-inputs.json').read_text());exe='/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'
assert not (D/'restricted-build-result.json').exists()
for m,r in inputs['module_records'].items():
 assert sha(Path(r['source']))==r['source_sha256'] and sha(Path(r['artifact']))==r['artifact_sha256']
env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))};env['LEAN_PATH']=str(F)
results=[];code=0
for m in inputs['build_order']:
 src=F/(m+'.lean');out=src.with_suffix('.olean');cmd=[exe,'-DwarningAsError=true','-R',str(F),'-o',str(out),str(src)];start=time.monotonic()
 with (D/(m+'.log')).open('w') as log:p=subprocess.run(cmd,cwd=F,env=env,stdout=log,stderr=subprocess.STDOUT)
 row={'module':m,'exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'source_sha256':sha(src),'artifact_sha256':sha(out) if out.exists() else None,'artifact_matches_frozen_prototype':out.exists() and sha(out)==inputs['module_records'][m]['artifact_sha256']};results.append(row)
 if p.returncode:code=p.returncode;break
unchanged=all(sha(Path(r['source']))==r['source_sha256'] and sha(Path(r['artifact']))==r['artifact_sha256'] for r in inputs['module_records'].values())
result={'status':'passed' if code==0 and len(results)==4 and unchanged else 'failed','exit_code':code,'inputs_sha256':sha(D/'restricted-inputs.json'),'search_path':[str(F)],'external_project_library_paths':[],'all_bound_sources_artifacts_unchanged':unchanged,'results':results,'fresh_axiom_queries':0,'axiom_evidence':'Reuse separate fresh Z/audit all-owned builtin/memo queries; this execution verifies isolated compilation only.'}
(D/'restricted-build-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2));raise SystemExit(code)
