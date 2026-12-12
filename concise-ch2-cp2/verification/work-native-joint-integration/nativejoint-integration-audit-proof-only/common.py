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
 assert plan['build_mode']=='direct-lean-olean-only' and plan['full_lake_build_success'] is False
 assert sha(plan['direct_build_plan'])==plan['direct_build_plan_sha256']
 assert sha(plan['direct_build_runner'])==plan['direct_build_runner_sha256']
 for origin_name in ['v2-origin.json','v3-origin.json']:
  origin=read(A/origin_name);rehash(origin['files']);assert sha(origin['review'])==origin['review_sha256']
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
  if not row['exists']:assert not p.exists() and not p.is_symlink(),p
  if row['exists']:
   if p.is_relative_to(R/'.lake/build/lib/lean'):project_file(p,R/'.lake/build/lib/lean')
   assert sha(p)==row['sha256'],p

def verify_receipts(plan,app,receipt):
 from receipt_direct import verify_direct_receipts
 return verify_direct_receipts(plan,app,receipt)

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
 for p in conditions['absent_sidecars']:assert not Path(p).exists() and not Path(p).is_symlink(),p
 verify_sidecars(conditions['import_sidecars'])
