"""Read-only checks shared by the main NativeJoint audit runner and verifier."""
from pathlib import Path
import hashlib,json,re
A=Path(__file__).resolve().parent;I=A.parent;R=I.parents[1]
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def write(p,x):
 p=Path(p);assert not p.exists(),p;p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def rehash(files):
 for p,h in files.items():assert Path(p).is_file() and sha(p)==h,p
def verify_preparation():
 plan=read(A/'plan.json');assert plan['owned_module_count']==len(set(plan['owned_modules']))==121
 assert plan['target_root']==str(R) and '/fpl/v2' not in str(R)
 assert sha(plan['application_plan'])==plan['application_plan_sha256']
 assert sha(plan['source_manifest'])==plan['source_manifest_sha256']
 assert sha(plan['compiler'])==plan['compiler_sha256']
 rehash(read(A/'preparation-inputs.json')['files'])
 app=read(plan['application_plan']);manifest=read(plan['source_manifest'])
 assert {r['module'] for r in app['install_sources']}==set(plan['owned_modules'])
 assert set(plan['raw_project_modules'])==(set(manifest['raw_import_closure']) & set(manifest['modules'])) | {plan['raw_umbrella']}
 assert len(plan['raw_project_modules'])==99
 return plan,app,manifest

def safe_roots(value):
 assert isinstance(value,str) and value
 roots=[]
 for entry in value.split(':'):
  assert entry,'Empty LEAN_PATH component'
  p=Path(entry);p=p if p.is_absolute() else R/p;p=p.resolve()
  allowed=p==R/'.lake/build/lib/lean' or p==L/'lib/lean' or (p.is_relative_to(R/'.lake/packages') and str(p).endswith('/.lake/build/lib/lean'))
  assert allowed,('Disallowed execution import root',str(p))
  roots.append(p)
 assert R/'.lake/build/lib/lean' in roots
 if L/'lib/lean' not in roots:roots.append(L/'lib/lean')
 assert len(set(roots))==len(roots),'Duplicate LEAN_PATH roots'
 return roots

def project_file(p,root):
 p=Path(p);root=Path(root)
 assert root.resolve()==root and p.resolve().is_relative_to(root),('Physical project fallback',str(p),str(p.resolve()))

def sidecar_rows(module,artifact):
 artifact=Path(artifact)
 if artifact.is_relative_to(R/'.lake/build/lib/lean'):project_file(artifact,R/'.lake/build/lib/lean')
 out=[]
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  p=Path(artifact).with_suffix(ext);row={'module':module,'path':str(p),'exists':p.is_file()}
  if row['exists']:
   if p.is_relative_to(R/'.lake/build/lib/lean'):project_file(p,R/'.lake/build/lib/lean')
   row['sha256']=sha(p)
  out.append(row)
 return out

def verify_sidecars(rows):
 for row in rows:
  p=Path(row['path']);assert p.is_file()==row['exists'],p
  if row['exists']:
   if p.is_relative_to(R/'.lake/build/lib/lean'):project_file(p,R/'.lake/build/lib/lean')
   assert sha(p)==row['sha256'],p

def verify_receipts(plan,app,receipt):
 receipt=Path(receipt).resolve();assert receipt==Path(plan['main_build_receipt'])
 b=read(receipt);assert b['status']=='passed' and b['exit_code']==0
 assert Path(b['cwd']).resolve()==R
 command=b['command'];assert isinstance(command,list) and 'build' in command and 'NativeJoint' in command
 assert Path(command[0]).resolve()==(L/'bin/lake').resolve(),command
 assert b['owned_module_count']==121 and len(b['source_files'])==121
 assert b['preserved_sources_posthash_equal'] and b['all_owned_artifacts_resolve_in_main_copy']
 assert b['lean']==plan['compiler'] and b['lean_sha256']==plan['compiler_sha256']
 assert Path(b['lake']).resolve()==(L/'bin/lake').resolve() and b['lake_sha256']==sha(L/'bin/lake')
 source_files={row['target']:row['source_sha256'] for row in app['install_sources']}
 assert b['source_files']==source_files
 for p in source_files:project_file(Path(p),R/'Joint')
 rehash(source_files)
 assert sha(R/'lakefile.lean')==app['lake_config']['after_sha256']
 rehash(app['main166_preservation']['unchanged_source_and_checker_files'])
 rows=b['owned_artifacts'];assert len(rows)==121 and {r['module'] for r in rows}==set(plan['owned_modules'])
 pins={str(receipt):sha(receipt),**source_files}
 for row in rows:
  n=row['module'];src=R/'Joint'/(n+'.lean');art=R/'.lake/build/lib/lean'/(n+'.olean')
  assert row['source']==str(src) and row['source_sha256']==source_files[str(src)]
  project_file(art,R/'.lake/build/lib/lean')
  assert row['artifact']==str(art) and sha(art)==row['artifact_sha256']
  pins[str(art)]=sha(art)
 expected_sides=[r for row in rows for r in sidecar_rows(row['module'],row['artifact'])]
 actual_sides=b['import_sidecars'];assert len(actual_sides)==484
 assert {r['path']:r for r in expected_sides}=={r['path']:r for r in actual_sides}
 verify_sidecars(actual_sides)
 for row in actual_sides:
  if row['exists']:pins[row['path']]=row['sha256']
 ip=receipt.parent/'inputs.json';assert sha(ip)==b['inputs_sha256'];pins[str(ip)]=sha(ip)
 build_inputs=read(ip);rehash(build_inputs['files']);pins.update(build_inputs['files'])
 assert build_inputs['source_files']==source_files and Path(build_inputs['cwd']).resolve()==R
 assert build_inputs['command']==command
 for path in build_inputs.get('absent_sidecars',[]):assert not Path(path).exists(),path
 if 'import_sidecars' in build_inputs:verify_sidecars(build_inputs['import_sidecars'])
 log=Path(b.get('output_log',str(receipt.parent/'output.log')))
 assert sha(log)==b['output_log_sha256'];pins[str(log)]=sha(log)
 assert b['all_bound_files_unchanged']
 install=Path(plan['installation_receipt']);installed=read(install)
 assert installed['status'] in {'passed','installed','installation-passed','installed-and-verified'}
 assert installed['approved_plan_sha256']==plan['application_plan_sha256']
 assert installed['source_files']==source_files and installed['installed_source_count']==121
 assert installed['all_bound_files_unchanged'] and installed['preserved_existing_sources_and_checker_unchanged']
 rehash(installed['preserved_files']);pins.update(installed['preserved_files'])
 assert b['installation_receipt_sha256']==sha(install) and Path(b['installation_receipt']).resolve()==install.resolve()
 assert b['owned_artifacts_sha256']==sha(receipt.parent/'owned-artifacts.json')
 assert b['import_sidecars_sha256']==sha(receipt.parent/'import-sidecars.json')
 assert read(receipt.parent/'owned-artifacts.json')==rows and read(receipt.parent/'import-sidecars.json')==actual_sides
 pins[str(receipt.parent/'owned-artifacts.json')]=b['owned_artifacts_sha256']
 pins[str(receipt.parent/'import-sidecars.json')]=b['import_sidecars_sha256']
 pins[str(install)]=sha(install)
 fresh=Path(plan['fresh_candidate_gate']);f=read(fresh)
 assert f['status']=='fresh-project-source-build-passed' and f['stages']==230
 assert f['all_sources_exact_reviewed_candidate'] and f['no_prior_project_artifact_fallback']
 assert installed['fresh_build_gate_sha256']==sha(fresh)
 pins[str(fresh)]=sha(fresh)
 roots=safe_roots(b['LEAN_PATH'])
 conditions={'absent_sidecars':build_inputs.get('absent_sidecars',[]),'import_sidecars':build_inputs.get('import_sidecars',[])}
 return b,roots,pins,conditions

def raw_source_closure(plan,manifest):
 pending=[plan['raw_umbrella']];seen=set();external=set();files={}
 while pending:
  n=pending.pop()
  if n in seen:continue
  seen.add(n)
  p=R/'Joint'/(n+'.lean') if n in plan['owned_modules'] else R/Path(*n.split('.')).with_suffix('.lean')
  assert p.is_file(),p;files[str(p)]=sha(p)
  imports=[]
  for line in p.read_text().splitlines():
   m=re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$',line)
   if m:imports+=m.group(1).split('--',1)[0].split()
  for dep in imports:
   if dep in manifest['modules'] or dep in plan['owned_modules']:pending.append(dep)
   else:external.add(dep)
 assert seen==set(plan['raw_project_modules'])
 assert external=={'Init'},external
 return {'project_modules':sorted(seen),'external_direct_imports':sorted(external),'files':files}


def verify_receipt_conditions(conditions):
 for p in conditions['absent_sidecars']:assert not Path(p).exists(),p
 verify_sidecars(conditions['import_sidecars'])
