#!/usr/bin/env python3
"""Apply the exact root-reviewed addition only after the fresh build gate."""
from pathlib import Path
import hashlib,json,shutil,datetime

A=Path(__file__).resolve().parent;D=A.parent;R=D.parent.parent;P=D/'main-application-plan'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
def save(p,x):
 assert not p.exists(),p
 p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')

def main():
 review=P/'root-independent-review.json';assert sha(review)=='91b832d18af863e0f28643d31dbda46897647605b8a5ab2e59a2b2941722a102'
 approval=read(review);assert approval['status']=='review-passed-application-gated-on-fresh-build' and not approval['unresolved']
 for p,h in approval['reviewed_files'].items():assert sha(p)==h,p
 plan=read(P/'plan.json');assert Path(plan['target_root'])==R and R.name=='concise-ch2-cp2'
 gate=D/'fresh-build-summary.json';fresh=read(gate)
 assert fresh['status']=='fresh-project-source-build-passed' and fresh['stages']==230
 assert fresh['all_source_snapshots_results_logs_outputs_rehashed'] and fresh['no_prior_project_artifact_fallback']
 for p,h in fresh['evidence'].items():assert sha(p)==h,p
 for row in fresh['records']:
  assert sha(row['artifact'])==row['artifact_sha256'] and sha(row['result'])==row['result_sha256']
 preservation=read(plan['main166_preservation']['input_manifest'])['files']
 for p,h in preservation.items():assert sha(p)==h,p
 source_manifest=read(D/'import-manifest.json')
 for n,v in source_manifest['modules'].items():
  if n.startswith(('Concise.','Drk.')):
   assert sha(R/Path(*n.split('.')).with_suffix('.lean'))==v['source_sha256'],n
 target_dir=R/'Joint';assert not target_dir.is_symlink()
 for row in plan['install_sources']:
  target=Path(row['target']);assert target.parent==target_dir and target.suffix=='.lean'
  assert not target.exists() and sha(row['source'])==row['source_sha256'],target
 lake=plan['lake_config'];assert Path(lake['original'])==R/'lakefile.lean'
 assert sha(lake['original'])==lake['before_sha256'] and sha(lake['candidate'])==lake['after_sha256']
 assert Path(lake['candidate']).read_bytes().startswith(Path(lake['original']).read_bytes())
 B=A/'install-attempt-1';B.mkdir()
 bound={str(p):sha(p) for p in [review,P/'plan.json',gate,Path(__file__),Path(lake['candidate'])]}
 bound.update({row['source']:row['source_sha256'] for row in plan['install_sources']})
 save(B/'inputs.json',{'files':bound,'preserved_before':preservation,'source_manifest_sha256':sha(D/'import-manifest.json')})
 shutil.copyfile(R/'lakefile.lean',B/'lakefile-before.lean')
 installed=[]
 try:
  target_dir.mkdir(exist_ok=True)
  for row in plan['install_sources']:
   dest=Path(row['target'])
   with dest.open('xb') as f:f.write(Path(row['source']).read_bytes())
   assert sha(dest)==row['source_sha256'];installed.append(str(dest))
  assert sha(R/'lakefile.lean')==lake['before_sha256']
  temporary=R/'.nativejoint-lakefile-install.tmp';assert not temporary.exists()
  with temporary.open('xb') as f:f.write(Path(lake['candidate']).read_bytes())
  assert sha(temporary)==lake['after_sha256'];temporary.replace(R/'lakefile.lean')
  assert sha(R/'lakefile.lean')==lake['after_sha256']
  preserved={p:h for p,h in preservation.items() if p!=str(R/'lakefile.lean')}
  assert all(sha(p)==h for p,h in preserved.items())
  assert all(sha(p)==h for p,h in bound.items())
  result={'status':'passed','installed_source_count':len(installed),
   'source_files':{row['target']:row['source_sha256'] for row in plan['install_sources']},
   'lakefile':str(R/'lakefile.lean'),'lakefile_before_sha256':lake['before_sha256'],'lakefile_after_sha256':lake['after_sha256'],
   'all_bound_files_unchanged':True,'preserved_existing_sources_and_checker_unchanged':True,
   'preserved_files':preserved,'approved_plan':str(P/'plan.json'),'approved_plan_sha256':sha(P/'plan.json'),
   'root_review':str(review),'root_review_sha256':sha(review),'fresh_build_gate':str(gate),'fresh_build_gate_sha256':sha(gate),
   'inputs_sha256':sha(B/'inputs.json'),'main166_Lean_source_count':166,'existing_source_replacements':0,
   'existing_default_Concise_and_CheckSuite_preserved':True,'original_written':False,
   'next':'Actual copied-project Lake build and separate NativeJoint audit remain required.'}
 except BaseException as e:
  result={'status':'failed','error':repr(e),'installed_so_far':installed,'inputs_sha256':sha(B/'inputs.json'),
          'original_written':False,'note':'Partial newly created files are retained for explicit recovery; no existing Lean source was replaced.'}
  save(A/'result.json',result);raise
 save(A/'result.json',result);print(json.dumps(result,indent=2))

if __name__=='__main__':main()
