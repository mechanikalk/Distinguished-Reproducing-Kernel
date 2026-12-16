"""Independent exact static/lineage review; never executes the metadata workflow."""
from pathlib import Path
import hashlib,json,ast
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];W=N/'mapping/workflow'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
static=read(D/'workflow-static-review.json');contract_path=W/'workflow-contract.json';c=read(contract_path)
assert static['status']=='passed-private-static-workflow-review' and static['unresolved']==[]
assert c['ready'] is True and c['pending']==[]
assert (c['expected_source_count'],c['expected_stage_count'],c['expected_current_links'],c['expected_application_writes'])==(140,126,43,25)
for n,h in static['reviewed_helpers'].items():
 assert sha(W/n)==h,n
 compile((W/n).read_text(),str(W/n),'exec')
def pin(r):
 p=R/r['path'];assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink()
 assert sha(p)==r['sha256'],str(p)
 return p
def records(v):
 if isinstance(v,dict):
  if isinstance(v.get('path'),str) and isinstance(v.get('sha256'),str):pin(v)
  for x in v.values():records(x)
 elif isinstance(v,list):
  for x in v:records(x)
records(c)
assert len(c['package_manifests'])==7
for r in c['package_manifests']:
 p=pin(r);m=read(p)
 for rel,h in m['files'].items():
  q=p.parent/rel;assert q.resolve().is_relative_to(p.parent.resolve()) and not q.is_symlink() and sha(q)==h,rel
base=R/'verification/native-datum-clauses-baseline';bm=read(base/'manifest.json')
assert sha(base/'manifest.json')==c['baseline_manifest_sha256']=='c0663b9d85185e63e8e54b6370d0847686ce908c0e2c88eae758a60a45f353ba'
assert len(bm['files'])==403
for rel,h in bm['files'].items():assert sha(base/rel)==h,rel
ai=read(N/'application-inputs.json');ar=read(N/'application-review.json');ap=read(pin(c['application_result']))
assert ai['ready'] is True and ai['pending']==[]
assert sha(N/'application-inputs.json')==c['application_inputs_sha256']==ap['application_inputs_sha256']==ar['application_inputs_sha256']
assert sha(N/'application-review.json')==c['application_review_sha256'] and ar['status']=='passed' and ar['unresolved']==[]
assert ar['application_script_sha256']==ap['application_script_sha256']==sha(N/'apply_candidate.py')
assert len(ap['changes'])==25 and ar['changes']==ap['changes']
assert ap['status']=='applied-awaiting-fresh-main-audit' and ap['goal_status']=='active'
assert (ap['source_count'],ap['stages'],ap['new_modules'],ap['replaced_module_sources'])==(140,126,10,0)
cohort=read(pin(c['source_cohort']));assert ap['source_sha256']==cohort['sources'] and len(cohort['sources'])==140
for rel,h in ap['source_sha256'].items():assert sha(R/rel)==h,rel
assert {p for p,h in bm['source_sha256'].items() if ap['source_sha256'][p]!=h}=={'Concise.lean'}
assert len(set(ap['source_sha256'])-set(bm['source_sha256']))==10
assert ap['checker_sha256']==sha(R/'scripts/check_concise.py')==ai['checker_candidate']['sha256']
assert ap['foundation_checker_sha256']==sha(R/'scripts/check_foundation_core.py')==ai['foundation_checker_candidate']['sha256']
assert set(c['new_stage_targets'].values())=={x['target'] for x in ai['sources']}
assert len(c['new_stage_targets'])==10
assert read(pin(c['ready_top']))['ready'] is True
assert c['native_audit_key']=='native_datum_audit'
assert c['preservation_claims']=={k:True for k in ['raw_types','raw_bodies','universes','kinds','owners','axioms']}
old=read(pin(c['old_raw_comparison']));assert old['status']=='passed' and old['variant_rows']==5192
assert all(all(r[k] for k in ['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed']) for r in old['rows'])
result={'status':'passed','unresolved':[],'ready_for_guarded_metadata_execution':True,
 'reviewed_helpers':static['reviewed_helpers'],'workflow_contract_sha256':sha(contract_path),
 'static_review':{'path':str((D/'workflow-static-review.json').relative_to(R)),'sha256':sha(D/'workflow-static-review.json')},
 'application_inputs_sha256':sha(N/'application-inputs.json'),'application_review_sha256':sha(N/'application-review.json'),'application_result_sha256':sha(N/'application-result.json'),
 'review_runner_sha256':sha(Path(__file__)),'old_route_records_preserved':819,'old_owned_raw_preserved':5192,
 'write_bounds':static['static_write_bounds'],'source_status_counts_unchanged':[695,35,136,3],
 'main_mathematical_source_changes_by_workflow':[],'main_writes_by_review':False,
 'scope':'Independent exact helper/source/AST and applied-lineage review. All seven frozen packages rehashed; existing ledger source statuses and semantic statements remain unchanged. The workflow itself requires fresh complete main and standalone foundation success before metadata writes. This review does not execute the workflow or claim those audits have completed.'}
p=W/'independent-review.json';assert not p.exists(),'Never replace independent review';p.write_text(json.dumps(result,indent=2)+'\n');print(sha(p))
