#!/usr/bin/env python3
"""Build the installed copied-project NativeJoint library and bind its outputs."""
from pathlib import Path
import hashlib,json,os,subprocess,time

A=Path(__file__).resolve().parent;D=A.parent;R=D.parent.parent;P=D/'main-application-plan'
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
def save(p,x):
 assert not p.exists(),p
 p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')

def main():
 install=A/'result.json';ir=read(install);assert ir['status']=='passed' and ir['installed_source_count']==121
 plan=read(P/'plan.json');B=A/'main-lake-build';B.mkdir()
 sources={row['target']:row['source_sha256'] for row in plan['install_sources']}
 assert sources==ir['source_files']
 preserved=dict(ir['preserved_files'])
 snapshot=read(R/'provenance/source-snapshot.json')['files']
 for rel,h in snapshot.items():
  if rel.startswith('Drk/') and rel.endswith('.lean'):preserved[str(R/rel)]=h
 bound={**sources,**preserved}
 for p in [Path(__file__),install,P/'plan.json',P/'root-independent-review.json',D/'fresh-build-summary.json',
           R/'lakefile.lean',R/'lean-toolchain',R/'lake-manifest.json',L/'bin/lean',L/'bin/lake']:
  bound[str(p)]=sha(p)
 assert sha(R/'lakefile.lean')==ir['lakefile_after_sha256']
 for p,h in bound.items():assert sha(p)==h,p
 old_artifacts={}
 for source in preserved:
  p=Path(source)
  if p.suffix=='.lean' and p.is_relative_to(R) and (p.relative_to(R).parts[0]=='Concise' or p.name=='Concise.lean'):
   artifact=R/'.lake/build/lib/lean'/p.relative_to(R).with_suffix('.olean')
   if artifact.exists():old_artifacts[str(artifact)]=sha(artifact)
 command=[str(L/'bin/lake'),'--rehash','--wfail','build','NativeJoint']
 env=dict(os.environ);env.pop('LEAN_PATH',None);env.pop('LEAN_SRC_PATH',None)
 env['PATH']=str(L/'bin')+os.pathsep+env.get('PATH','');env['LEAN_SYSROOT']=str(L)
 save(B/'inputs.json',{'files':bound,'source_files':sources,'preserved_source_files':preserved,
    'prior_Concise_primary_artifacts':old_artifacts,'command':command,'cwd':str(R),
    'environment':{'LEAN_PATH':'unset before Lake','LEAN_SRC_PATH':'unset before Lake','LEAN_SYSROOT':str(L),'PATH_prefix':str(L/'bin')},
    'scope':'Source/tool/receipt pins unchanged; owned artifacts are produced by this actual main-copy Lake build.'})
 start=time.monotonic()
 with (B/'output.log').open('x') as log:
  proc=subprocess.Popen(command,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT)
  save(B/'process.json',{'pid':proc.pid,'command':command,'cwd':str(R)})
  print(json.dumps({'event':'started','pid':proc.pid,'command':command,'cwd':str(R)}),flush=True)
  try:
   code=proc.wait()
  except BaseException:
   proc.terminate()
   try:proc.wait(timeout=10)
   except subprocess.TimeoutExpired:proc.kill();proc.wait()
   raise
 unchanged=all(sha(p)==h for p,h in bound.items())
 result={'status':'failed','exit_code':code,'seconds':time.monotonic()-start,'command':command,'cwd':str(R),
   'lean':str(L/'bin/lean'),'lean_sha256':sha(L/'bin/lean'),'lake':str(L/'bin/lake'),'lake_sha256':sha(L/'bin/lake'),
   'inputs_sha256':sha(B/'inputs.json'),'all_bound_files_unchanged':unchanged,
   'output_log':str(B/'output.log'),'output_log_sha256':sha(B/'output.log'),'source_files':sources,
   'preserved_sources_posthash_equal':all(sha(p)==h for p,h in preserved.items()),
   'installation_receipt':str(install),'installation_receipt_sha256':sha(install),
   'existing_Concise_primary_artifacts_changed':[p for p,h in old_artifacts.items() if not Path(p).exists() or sha(p)!=h],
   'original_written':False}
 if code==0 and unchanged:
  envcmd=[str(L/'bin/lake'),'env','printenv','LEAN_PATH']
  resolved=subprocess.run(envcmd,cwd=R,env=env,text=True,capture_output=True)
  (B/'lake-env.stdout').write_text(resolved.stdout);(B/'lake-env.stderr').write_text(resolved.stderr)
  assert resolved.returncode==0
  roots=[Path(p) if Path(p).is_absolute() else R/p for p in resolved.stdout.strip().split(':') if p]
  roots=[p.resolve() for p in roots];roots.append(L/'lib/lean')
  owned=[];sidecars=[]
  for row in plan['install_sources']:
   rel=Path(*row['module'].split('.')).with_suffix('.olean');artifact=R/'.lake/build/lib/lean'/rel
   actual=next(root/rel for root in roots if (root/rel).is_file());assert actual==artifact,(row['module'],actual)
   owned.append({'module':row['module'],'source':row['target'],'source_sha256':row['source_sha256'],
                 'artifact':str(artifact),'artifact_sha256':sha(artifact)})
   for suffix in ['.olean.private','.olean.server','.ilean','.ir']:
    q=artifact.with_suffix(suffix);s={'module':row['module'],'path':str(q),'exists':q.exists()}
    if q.exists():s['sha256']=sha(q)
    sidecars.append(s)
  assert len(owned)==121 and len(sidecars)==484
  save(B/'owned-artifacts.json',owned);save(B/'import-sidecars.json',sidecars)
  result.update({'status':'passed','LEAN_PATH':':'.join(map(str,roots[:-1])),'LEAN_PATH_raw':resolved.stdout.strip(),
      'environment_command':envcmd,'owned_artifacts':owned,'import_sidecars':sidecars,'owned_module_count':121,
      'owned_artifacts_sha256':sha(B/'owned-artifacts.json'),'import_sidecars_sha256':sha(B/'import-sidecars.json'),
      'all_owned_artifacts_resolve_in_main_copy':True})
 save(B/'result.json',result)
 print(json.dumps({k:v for k,v in result.items() if k not in ['source_files','owned_artifacts','import_sidecars']},indent=2),flush=True)
 assert result['status']=='passed'

if __name__=='__main__':
 try:main()
 except BaseException as error:
  receipt=A/'main-lake-build/result.json'
  if receipt.parent.exists() and not receipt.exists():
   save(receipt,{'status':'failed','error':repr(error),'helper_sha256':sha(__file__),
       'note':'The main-build attempt and logs are retained; no successful build is claimed.'})
  raise
