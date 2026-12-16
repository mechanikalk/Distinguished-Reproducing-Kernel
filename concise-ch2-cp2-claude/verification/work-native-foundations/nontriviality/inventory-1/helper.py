from pathlib import Path
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent
A=D/'inventory-1'; A.mkdir()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
cohort=read(D/'source-cohort.json'); files={}; sidecars={}
def bind(p,expected=None):
 p=Path(p); h=sha(p)
 if expected is not None: assert h==expected,(p,'hash mismatch')
 if str(p) in files: assert files[str(p)]==h
 files[str(p)]=h
for p in [Path(__file__),D/'NontrivialityAxioms.lean',D/'source-cohort.json',D/'summary.json',D/'public-theorem-axioms.json',D/'scope.json']:
 bind(p)
for row in cohort['modules']:
 for k in ['source','artifact','build_result']: bind(row[k],row[k+'_sha256'])
 B=Path(row['build_result']).parent; r=read(B/'result.json'); i=read(B/'inputs.json')
 assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged']
 bind(B/'inputs.json',r['inputs_sha256']);bind(B/'compile.log',r['compile_log_sha256'])
 bind(B/'source.lean',r['source_snapshot_sha256']);bind(B/'helper.py');bind(B/'LEAN_PATH')
 for p,h in i['files'].items():bind(p,h)
 for loc in i['sidecar_locations']:
  p=Path(loc['path']);assert p.exists()==loc['exists'],p
  if loc['exists']:bind(p,loc['sha256'])
  sidecars[str(p)]=loc
 for suffix in ['.olean.private','.olean.server','.ilean','.ir']:
  p=Path(row['artifact']).with_suffix(suffix); loc={'path':str(p),'exists':p.exists()}
  if p.exists():bind(p);loc['sha256']=sha(p)
  sidecars[str(p)]=loc
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean');bind(L)
lp=(D/'membership-build-1/LEAN_PATH').read_text().strip()
cmd=[str(L),'-DwarningAsError=true','-R',str(D),str(D/'NontrivialityAxioms.lean')]
inputs={'files':files,'sidecar_locations':list(sidecars.values()),'command':cmd,'cwd':str(D),'LEAN_PATH':lp,
'scope':'Complete compiled ownership and builtin axiom collection for four modules. Rehashes their strict source/artifact records and previously bound selected dependency inputs. Does not export a full transitive TYPE/BODY graph or claim a new complete imported-artifact pin forest.'}
(A/'inputs.json').write_text(json.dumps(inputs,indent=2,sort_keys=True)+'\n')
(A/'collector.lean').write_bytes((D/'NontrivialityAxioms.lean').read_bytes());(A/'helper.py').write_bytes(Path(__file__).read_bytes())
start=time.monotonic()
with (A/'output.log').open('x') as log:
 p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
unchanged=all(Path(p).is_file() and sha(p)==h for p,h in files.items()) and all(Path(r['path']).exists()==r['exists'] for r in sidecars.values())
result={'status':'passed' if p.returncode==0 and unchanged else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(A/'inputs.json'),'output_log_sha256':sha(A/'output.log'),'bound_inputs_unchanged':unchanged,'proof_sources_or_artifacts_rebuilt':False,'full_dependency_graph_audit_performed':False}
if (A/'owned-axioms.json').exists():result['owned_axioms_sha256']=sha(A/'owned-axioms.json')
(A/'result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n');print(json.dumps(result),flush=True);print((A/'output.log').read_text()[-2000:],flush=True)
raise SystemExit(0 if result['status']=='passed' else 1)
