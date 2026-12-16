"""Freeze the reviewed three-module cohort and preserve all development evidence."""
from pathlib import Path
import sys,json,hashlib,shutil
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
review_path=Path(sys.argv[1]).resolve();review=read(review_path)
assert str(review.get('status','')).endswith('passed') and review.get('unresolved')==[]
reviewed=review['reviewed_files']
cohort=read(D/'audit/source-cohort.json');assert len(cohort)==3
for row in cohort:
 for key,hash_key in [('source','source_sha256'),('artifact','artifact_sha256')]:
  assert reviewed[row[key]]==row[hash_key]==sha(row[key])
for name in ['source-cohort','summary','result','inputs','owned-axioms','full-graph']:
 p=D/'audit'/(name+'.json');assert reviewed[str(p)]==sha(p)
assert reviewed[str(D/'README.md')]==sha(D/'README.md')
for p,h in reviewed.items():assert sha(p)==h,p
for audit in ['audit']:
 A=D/audit;assert read(A/'summary.json')['status']=='passed' and read(A/'result.json')['exit_code']==0
 assert read(A/'result.json')['inputs_sha256']==sha(A/'inputs.json')
 for p,h in read(A/'inputs.json')['files'].items():assert sha(p)==h,p
 for row in read(A/'import-sidecars.json'):
  p=Path(row['path']);assert p.is_file()==row['exists']
  if row['exists']:assert sha(p)==row['sha256']
  else:assert not p.exists() and not p.is_symlink()
C=D/'checkpoint';assert not C.exists();C.mkdir()
files={}
for p in sorted(D.rglob('*')):
 if not p.is_file() or p.is_relative_to(C) or '__pycache__' in p.parts:continue
 rel=p.relative_to(D);target=C/rel;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)
 assert sha(target)==sha(p);files[str(rel)]=sha(target)
summary={'status':'frozen-reviewed-three-module-cohort','modules':[r['module'] for r in cohort],
 'review':str(review_path),'review_sha256':sha(review_path),'audit_summary_sha256':sha(D/'audit/summary.json'),
 'full_original_guarded_scalar_normalization_equality_reflection_soundness':True,'actual_constructed_inverse_used':True,'no_inference_rule_or_checker_change':True,
 'Mathlib_Drk_or_ComplexInterpretation_dependency':False,
 'field_point_group_quarter_turn_reflection_law_hypotheses':False,'PolynomialSafe_or_empty_guard_condition':False,
 'retained':['truth of actual selected nonzero guards and equality premises','Lean Init normalized Rat construction and proved arithmetic/order','measured Lean standard axioms'],
 'not_claimed':['arbitrary datum uniquely determines this carrier','complex completion','a new native proof of nonzero two or discharge of any target antecedent'],
 'main_or_original_source_writes':False,'historical_failed_builds_preserved':True}
(C/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');files['summary.json']=sha(C/'summary.json')
manifest={'status':'frozen-reviewed','files':files,'file_count':len(files),'summary_sha256':sha(C/'summary.json')}
(C/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
for rel,h in files.items():assert sha(C/rel)==h
print(json.dumps({'status':manifest['status'],'file_count':len(files),'manifest_sha256':sha(C/'manifest.json'),'summary_sha256':sha(C/'summary.json')}))
