"""One bounded audit after reviewed installation and successful actual main direct proof-artifact build.
--check-plan verifies preparation only; --execute never builds or installs modules.
"""
from pathlib import Path
import argparse,os,subprocess,time,sys
from common import A,I,R,L,sha,read,write,rehash,verify_preparation,verify_receipts,verify_sidecars,sidecar_rows,raw_source_closure,project_file,verify_receipt_conditions

def main():
 p=argparse.ArgumentParser();p.add_argument('--check-plan',action='store_true');p.add_argument('--execute',action='store_true')
 p.add_argument('--review',type=Path);p.add_argument('--receipt',type=Path);p.add_argument('--attempt',default='main-1')
 a=p.parse_args();assert a.check_plan != a.execute,'Choose exactly --check-plan or --execute'
 plan,app,manifest=verify_preparation()
 if a.check_plan:
  print('PASS preparation only:121 planned modules; frozen evidence pinned; main collection not executed.');return
 assert a.review and a.receipt,'Reviewed audit plan and main-build receipt required'
 review=read(a.review);assert review['status'] in {'passed','independent-review-passed','independent-audit-plan-review-passed'}
 assert not review.get('unresolved',[])
 reviewed=review['reviewed_files'];rehash(reviewed)
 for n in ['plan.json','Audit.lean','Probe.lean','common.py','receipt_direct.py','run.py','verify.py','provenance-catalog.json','preparation-inputs.json']:
  assert str(A/n) in reviewed,n
 build,roots,pins,receipt_conditions=verify_receipts(plan,app,a.receipt)
 for n,row in manifest['modules'].items():
  src=R/'Joint'/(n+'.lean') if n in plan['owned_modules'] else R/Path(*n.split('.')).with_suffix('.lean')
  project_file(src,R/'Joint' if n in plan['owned_modules'] else R/n.split('.')[0])
  assert src.is_file() and sha(src)==row['source_sha256'],('Project source drift',n)
  pins[str(src)]=sha(src)
 for n in set(manifest['modules'])|set(plan['owned_modules']):
  rel=Path(*n.split('.')).with_suffix('.olean')
  first=next((root/rel for root in roots if (root/rel).is_file()),None)
  assert first==R/'.lake/build/lib/lean'/rel,('Pre-probe project artifact shadow or fallback',n,str(first))
  project_file(first,R/'.lake/build/lib/lean')
 assert a.attempt and all(c.isalnum() or c in '-_' for c in a.attempt)
 B=A/'runs'/a.attempt;B.mkdir(parents=True,exist_ok=False)
 env={k:v for k,v in os.environ.items() if k not in {'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}}
 env.update(LEAN_PATH=':'.join(map(str,roots)),NATIVEJOINT_AUDIT_DIR=str(B))
 # No inherited shell library path may inject old candidate or verification artifacts.
 raw=raw_source_closure(plan,manifest);pins.update(raw['files']);write(B/'raw-source-closure.json',raw)
 for f in [A/'plan.json',A/'Audit.lean',A/'Probe.lean',A/'common.py',A/'receipt_direct.py',A/'run.py',A/'verify.py',A/'provenance-catalog.json',A/'preparation-inputs.json',a.review,Path(plan['compiler']),L/'bin/lake',R/'lakefile.lean',R/'lean-toolchain',R/'lake-manifest.json']:
  pins[str(f.resolve())]=sha(f)
 rehash(pins)
 lean=plan['compiler'];cmd=[lean,'-DwarningAsError=true','-s','262144',str(A/'Probe.lean')]
 start=time.monotonic()
 with (B/'probe.log').open('x') as log:
  probe=subprocess.run(cmd,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=plan['probe_timeout_seconds'])
 assert probe.returncode==0,('Import probe failed',str(B/'probe.log'))
 rehash(pins)
 imports=read(B/'probe-imports.json');assert set(plan['owned_modules'])<=set(imports)
 resolved=[];sides=[]
 for n in imports:
  rel=Path(*n.split('.')).with_suffix('.olean');art=next((root/rel for root in roots if (root/rel).is_file()),None);assert art,n
  project=n in manifest['modules'] or n in plan['owned_modules'] or n.startswith(('Concise.','Drk.'))
  if project:
   assert art==R/'.lake/build/lib/lean'/rel,('Project fallback',n,str(art))
   project_file(art,R/'.lake/build/lib/lean')
  row={'module':n,'artifact':str(art),'artifact_sha256':sha(art),'project_module':project};pins[str(art)]=sha(art)
  sources=[R/'Joint'/(n+'.lean')] if n in plan['owned_modules'] else [art.with_suffix('.lean'),Path(str(art).replace('/.lake/build/lib/lean/','/')).with_suffix('.lean')]
  if art.is_relative_to(L/'lib/lean'):sources.append(L/'src/lean'/rel.with_suffix('.lean'))
  src=next((f for f in sources if f.is_file()),None)
  if src:row.update(source=str(src),source_sha256=sha(src));pins[str(src)]=sha(src)
  if project:assert src is not None,n
  if n in manifest['modules']:assert sha(src)==manifest['modules'][n]['source_sha256'],n
  resolved.append(row)
  for side in sidecar_rows(n,art):
   sides.append(side)
   if side['exists']:pins[side['path']]=side['sha256']
 write(B/'resolved-imports.json',resolved);write(B/'import-sidecars.json',sides)
 for f in [B/'probe-imports.json',B/'probe.log',B/'raw-source-closure.json',B/'resolved-imports.json',B/'import-sidecars.json']:
  pins[str(f)]=sha(f)
 pins.update(read(A/'preparation-inputs.json')['files'])
 rehash(pins);verify_sidecars(sides);verify_receipt_conditions(receipt_conditions)
 cmd=[lean,'-DwarningAsError=true','-s','262144',str(A/'Audit.lean')]
 write(B/'inputs.json',{'files':pins,'LEAN_PATH':env['LEAN_PATH'],'command':cmd,'cwd':str(R),'main_build_receipt':str(a.receipt.resolve()),'review':str(a.review.resolve()),'timeout_seconds':plan['collector_timeout_seconds'],'main_build_sidecar_conditions':receipt_conditions})
 code=None;timed_out=False
 with (B/'output.log').open('x') as log:
  try:code=subprocess.run(cmd,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=plan['collector_timeout_seconds']).returncode
  except subprocess.TimeoutExpired:timed_out=True
 unchanged=True;side_same=True
 try:rehash(pins)
 except AssertionError:unchanged=False
 try:verify_sidecars(sides);verify_receipt_conditions(receipt_conditions)
 except AssertionError:side_same=False
 actual=read(B/'imported-modules.json') if (B/'imported-modules.json').exists() else []
 equal=set(actual)==set(imports)
 result={'status':'passed' if code==0 and unchanged and side_same and equal else 'failed','exit_code':code,'timed_out':timed_out,'seconds':time.monotonic()-start,'inputs_sha256':sha(B/'inputs.json'),'all_bound_files_unchanged':unchanged,'sidecar_hashes_and_absences_unchanged':side_same,'import_sets_equal':equal,'actual_imported_modules':len(imports),'sidecar_present_count':sum(r['exists'] for r in sides),'sidecar_absent_count':sum(not r['exists'] for r in sides),'output_log_sha256':sha(B/'output.log'),'build_mode':'direct-lean-olean-only','full_lake_build_success':False,'native_c_requested':False,'editor_info_requested':False,'main_source_or_artifact_writes':False,'original_written':False}
 write(B/'result.json',result);print(result,flush=True)
 assert result['status']=='passed',str(B/'result.json')
 from verify import verify
 verify(B)
if __name__=='__main__':main()
