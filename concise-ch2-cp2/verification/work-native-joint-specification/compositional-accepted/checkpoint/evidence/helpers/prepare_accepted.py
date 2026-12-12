#!/usr/bin/env python3
"""Export a source/artifact cohort only after all38 exact strict stages pass."""
from pathlib import Path
import argparse,json,shutil,sys
from cohort_common import D,J,sha,read,write,exact,verify_parent

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--plan',required=True);p.add_argument('--run-id',required=True);p.add_argument('--destination',default=str(J/'compositional-accepted'));a=p.parse_args()
 # No output directory is created until this entire current-state gate passes.
 evidence=verify_parent(a.plan,a.run_id)
 out=Path(a.destination).resolve();assert out.parent==J and out.name.startswith('compositional-accepted')
 assert not out.exists(),'Preserve an existing attempt; choose another explicit destination'
 out.mkdir();candidate=out/'candidate';candidate.mkdir();audit=out/'audit';audit.mkdir();bindings={};rows=[]
 def copy(p,q):
  p=Path(p);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);bindings[str(q)]={'origin':str(p),'sha256':sha(q)}
 try:
  for row in evidence['verified_stages']:
   rel=Path(row['module'].replace('.','/'))
   copy(row['source_snapshot'],candidate/rel.with_suffix('.lean'))
   for path,h in row['artifacts'].items():
    q=candidate/Path(path).relative_to(Path(evidence['run'])/'artifacts');copy(path,q);assert sha(q)==h
   rows.append({**row,'candidate_source':str(candidate/rel.with_suffix('.lean')),'candidate_artifact':str(candidate/rel.with_suffix('.olean'))})
  lit=evidence['original_literal'];name='NativeJointSpecificationLiteral'
  copy(lit['source'],candidate/(name+'.lean'));copy(Path(lit['source']).with_suffix('.olean'),candidate/(name+'.olean'))
  for suffix in ['.olean.private','.olean.server']:
   side=Path(lit['source']).with_suffix(suffix)
   if side.is_file():
    assert str(side) in evidence['common_inputs']['import_files'];copy(side,candidate/(name+suffix))
  for helper in ['cohort_common.py','prepare_accepted.py','run_accepted_audit.py','AcceptedAudit.lean.template']:
   copy(D/helper,out/'helpers'/helper)
  cohort={'status':'exported-complete-accepted-cohort-pending-owned-audit','generated_module_count':38,'supplemental_data_modules':[name],'audit_modules':[r['module'] for r in rows]+[name],'modules':rows,'original_literal':lit,'candidate':str(candidate),'plan_path':evidence['plan_path'],'plan_sha256':evidence['plan_sha256'],'root':evidence['plan']['root'],'namespace':evidence['plan']['namespace'],'top_module':evidence['plan']['stages'][-1]['module'],'bound_files':evidence['bound_files'],'common_inputs':evidence['common_inputs'],'copy_bindings':bindings,'scope':'The569 cAccepted declarations verify nodes of one fixed raw proof. Generated syntax/data/trace declarations are not counted as distinct mathematical propositions.'}
  write(out/'cohort.json',cohort);write(out/'copy-bindings.json',bindings)
  write(out/'export-result.json',{'status':'passed','source_and_artifact_pairs':39,'generated_modules':38,'whole_parent_stages_verified':38,'bound_files_unchanged':True,'cohort_sha256':sha(out/'cohort.json'),'candidate_written':True,'owned_audit_not_yet_run':True})
  exact(evidence['bound_files'])
  print(json.dumps({'status':'exported-awaiting-owned-audit','cohort':str(out/'cohort.json'),'cohort_sha256':sha(out/'cohort.json'),'modules':39},indent=2))
 except BaseException as e:
  write(out/'export-result.json',{'status':'failed','error':f'{type(e).__name__}: {e}'});raise

if __name__=='__main__':
 try:main()
 except (AssertionError,KeyError,OSError,ValueError) as e:
  print(json.dumps({'status':'rejected','error':f'{type(e).__name__}: {e}'}),file=sys.stderr);sys.exit(1)
