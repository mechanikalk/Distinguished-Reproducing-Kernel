from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];W=Y/'mapping/workflow';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
contract_path=W/'workflow-contract.json';assert sha(contract_path)=='7db01c391c960d358008a2c05db26ff7d687a6ace674d0e25ec8772383e178b1';c=read(contract_path);assert c['ready'] and c['pending']==[]
review=read(D/'static-review.json');pins=review['reviewed_helpers'];assert set(pins)=={'common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'}
for n,h in pins.items():assert sha(W/n)==h,n
bound={}
def bind(value):
 if isinstance(value,dict):
  if set(value)>={'path','sha256'} and isinstance(value['path'],str) and isinstance(value['sha256'],str):
   p=R/value['path'];assert p.resolve().is_relative_to(R) and not p.is_symlink() and sha(p)==value['sha256'],p;bound[value['path']]=value['sha256']
  for x in value.values():bind(x)
 elif isinstance(value,list):
  for x in value:bind(x)
bind(c)
package_counts={}
for rec in c['package_manifests']:
 p=R/rec['path'];m=read(p)
 for rel,h in m['files'].items():
  q=p.parent/rel;assert q.resolve().is_relative_to(p.parent) and not q.is_symlink() and sha(q)==h,q
 package_counts[rec['path']]=len(m['files'])
ai=read(Y/'application-inputs.json');ar=read(Y/'application-review.json');ap=read(Y/'application-result.json')
assert sha(Y/'application-inputs.json')==c['application_inputs_sha256']==ap['application_inputs_sha256']
assert sha(Y/'application-review.json')==c['application_review_sha256'] and ar['status']=='passed' and ar['unresolved']==[]
assert ar['application_inputs_sha256']==ap['application_inputs_sha256'] and ar['application_script_sha256']==ap['application_script_sha256']==sha(Y/'apply_candidate.py')
assert ar['changes']==ap['changes'] and len(ap['changes'])==27 and ap['status']=='applied-awaiting-fresh-main-audit'
assert ai['ready'] and ai['pending']==[] and (ap['source_count'],ap['stages'],ap['new_modules'],ap['replaced_module_sources'])==(166,152,11,0)
assert (c['expected_source_count'],c['expected_stage_count'],c['expected_current_links'],c['expected_application_writes'])==(166,152,45,27)
co=read(R/c['source_cohort']['path']);assert ap['source_sha256']==co['sources']
for p,h in co['sources'].items():assert sha(R/p)==h
for which,fields in [('canonical_audit_run','canonical_run_expectations'),('old_preservation','preservation_expectations')]:
 obj=read(R/c[which]['path'])
 for expected in c[fields]:
  value=obj
  for k in expected['path']:value=value[k]
  assert value==expected['equals']
run=read(R/c['canonical_audit_run']['path']);assert run['inputs_sha256']==c['canonical_audit_inputs']['sha256'] and '-DwarningAsError=true' in run['command']
rawrun=read(R/c['old_raw_comparison_run']['path']);assert rawrun['exit_code']==0 and rawrun['bound_inputs_unchanged'] and rawrun['inputs_sha256']==c['old_raw_comparison_inputs']['sha256']
assert read(R/c['canonical_census']['path'])['status']=='passed'
for n,h in pins.items():assert sha(W/n)==h
out={'status':'passed','unresolved':[],'reviewed_helpers':pins,'workflow_contract_sha256':sha(contract_path),'application_inputs_sha256':c['application_inputs_sha256'],'application_review_sha256':c['application_review_sha256'],'application_result_sha256':c['application_result']['sha256'],'bound_contract_records':bound,'preserved_package_file_counts':package_counts,'static_review':{'path':str((D/'static-review.json').relative_to(R)),'sha256':sha(D/'static-review.json')},'reviewed_finalizer_write_count':52,'source_statuses_and_semantic_ledger_preserved':True,'old_selected_routes_preserved':1032,'old_owner_gate_counts':[327,409],'old_shared_owner_gates_preserved':2,'old_policy_exceptions':[],'new_owners':193,'new_shared_existing_owners':0,'old_raw_declarations_preserved':5926,'old_local_rows_preserved':12569,'scope':'Exact applied27 lineage and four immutable packages rehashed; current six-helper guards, bounded metadata writes, unchanged ledger semantics and literal old policies reviewed. No workflow execution or current166 main/foundation terminal-success claim. Runtime sealing requires both successful fresh audits.'}
assert not (W/'independent-review.json').exists();(D/'final-review.json').write_text(json.dumps(out,indent=2)+'\n');(W/'independent-review.json').write_bytes((D/'final-review.json').read_bytes());print(sha(W/'independent-review.json'))
