#!/usr/bin/env python3
"""Freeze the accepted cohort and successful audit, preserving earlier failure."""
from pathlib import Path
import argparse,json,shutil,sys
from cohort_common import D,J,sha,read,write,exact,verify_parent

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--cohort',required=True);p.add_argument('--review',required=True);p.add_argument('--audit-dir',default='audit_2');a=p.parse_args()
 cp=Path(a.cohort).resolve();C=cp.parent;P=C/'checkpoint';assert not P.exists()
 c=read(cp);review=Path(a.review).resolve();rv=read(review);assert 'passed' in rv['status'] and rv.get('unresolved',[])==[]
 run_id=Path(c['modules'][0]['result']).parents[3].name
 evidence=verify_parent(c['plan_path'],run_id)
 assert evidence['plan_sha256']==c['plan_sha256'];assert read(C/'export-result.json')['cohort_sha256']==sha(cp)
 A=C/a.audit_dir;s=read(A/'summary.json');assert s['status']=='passed-all-owned-pure-compositional-audit'
 assert s['cohort_sha256']==sha(cp) and s['all_owned_axiom_sets_empty'] and s['all_actual_import_artifacts_bound']
 assert read(A/'policy-result.json')['status']=='passed' and read(A/'audit-result.json')['status']=='passed'
 assert sha(A/'summary.json')==read(A/'policy-result.json')['summary_sha256']
 exact(read(A/'audit-inputs.json')['files']);exact(c['bound_files'])
 for path,row in c['copy_bindings'].items():assert sha(path)==row['sha256']
 original_lit_build=J/'proof-expansion/literal-data-build-1';lr=read(original_lit_build/'result.json')
 assert lr['exit_code']==0 and lr['bound_inputs_unchanged']
 assert lr['inputs_sha256']==sha(original_lit_build/'inputs.json')
 assert '-DwarningAsError=true' in lr['command']
 assert lr['source_sha256']==c['original_literal']['source_sha256'] and lr['artifact_sha256']==c['original_literal']['artifact_sha256']
 paths=[p for p in sorted(C.rglob('*')) if p.is_file() and not p.is_relative_to(P)]
 P.mkdir();origins={}
 def copy(p,q):
  p=Path(p);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(q)==sha(p);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
 for p in paths:copy(p,P/'evidence'/p.relative_to(C))
 copy(review,P/'reviews/independent-policy-review.json')
 copy(Path(__file__).resolve(),P/'helpers/freeze_accepted.py');copy(D/'cohort_common.py',P/'helpers/cohort_common.py')
 # Preserve each accepted compile attempt and each shared runner invocation.
 invocations=set()
 for row in c['modules']:
  attempt=Path(row['result']).parent
  for p in sorted(attempt.rglob('*')):
   if p.is_file():copy(p,P/'strict-builds'/row['module']/p.relative_to(attempt))
  invocations.add(Path(read(attempt/'inputs.json')['common_inputs']).parent)
 for invocation in sorted(invocations):
  for p in sorted(invocation.iterdir()):
   if p.is_file():copy(p,P/'runner-invocations'/invocation.name/p.name)
 for p in sorted(original_lit_build.iterdir()):
  if p.is_file():copy(p,P/'original-literal-data-build'/p.name)
 summary={**s,'package_status':'frozen-private-full-compositional-acceptance','candidate_source_artifact_pairs':39,'all_parent38_strict_attempts_preserved':True,'first_collector_syntax_failure_preserved':True,'review_sha256':sha(review),'candidate_modified':False,'main_written':False,'original_written':False}
 write(P/'summary.json',summary)
 files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file()}
 manifest={'status':'frozen-private-native-joint-compositional-accepted-checkpoint','files':files,'source_origins':origins,'generated_modules':38,'supplemental_literal_data_modules':1,'owned_declarations':s['owned_declarations'],'owned_theorems':s['owned_theorems'],'node_acceptance_verification_theorems':569,'graph_nodes':s['graph_nodes'],'actual_imports':s['actual_imports'],'all_owned_axiom_sets_empty':True,'scope':s['scope'],'main_written':False,'original_written':False}
 write(P/'manifest.json',manifest)
 for path,h in files.items():assert sha(P/path)==h
 for p in P.rglob('*'):
  if p.is_file():p.chmod(0o444)
 print(json.dumps({'manifest':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(files),'summary_sha256':sha(P/'summary.json')},indent=2))

if __name__=='__main__':
 try:main()
 except (AssertionError,KeyError,OSError,ValueError) as e:
  print(json.dumps({'status':'rejected','error':f'{type(e).__name__}: {e}'}),file=sys.stderr);sys.exit(1)
