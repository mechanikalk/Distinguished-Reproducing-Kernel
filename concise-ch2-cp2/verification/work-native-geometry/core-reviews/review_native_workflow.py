"""Read-only exact workflow/application bindings; does not execute workflow actions."""
from pathlib import Path
import ast,hashlib,json
Q=Path(__file__).resolve().parents[1];R=Q.parents[1];W=Q/'mapping/workflow';B=Q.parent/'native-geometry-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
helpers={'common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'}
prior=read(Q/'core-reviews/native-workflow-static-review.json');doc=read(Q/'core-reviews/native-workflow-documentation-supplement.json')
for n in helpers:
 ast.parse((W/n).read_text())
 expected=doc['new_helper_sha256'] if n=='documentation.py' else prior['reviewed_helpers'][n]
 assert sha(W/n)==expected,n
contract=read(W/'workflow-contract.json');assert sha(W/'workflow-contract.json')=='257f8b46c5a8d5badbeb6db19526172d428fa20bf9b7268e04a3e0db5da1fe2c'
assert contract['ready'] is True and contract['pending']==[]
previous=read(W/'workflow-contract-packages-fixed.json')
assert {k for k in set(contract)|set(previous) if contract.get(k)!=previous.get(k)}=={'ready','pending','application_inputs_sha256','application_review_sha256','application_result','execution_boundary'}
pins=[]
def bind(x):
 if isinstance(x,dict):
  if isinstance(x.get('path'),str) and isinstance(x.get('sha256'),str):
   p=R/x['path'];assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink();assert sha(p)==x['sha256'],x['path'];pins.append(x)
  for v in x.values():bind(v)
 elif isinstance(x,list):
  for v in x:bind(v)
bind(contract)
for package in contract['package_manifests']:
 p=R/package['path'];m=read(p)
 for n,h in m['files'].items():
  f=p.parent/n;assert f.resolve().is_relative_to(p.parent.resolve()) and not f.is_symlink() and sha(f)==h,n
assert len(contract['package_manifests'])==7
assert sha(B/'manifest.json')==contract['baseline_manifest_sha256']
bm=read(B/'manifest.json')
for n,h in bm['files'].items():assert sha(B/n)==h,n
for n,h in contract['baseline_workflow_helpers'].items():assert sha(R/n)==h,n
ai=read(Q/'application-inputs.json');ar=read(Q/'application-review.json');app=read(Q/'application-result.json')
assert ai['ready'] and not ai['pending'] and ar['status']=='passed' and not ar['unresolved']
assert sha(Q/'application-inputs.json')==contract['application_inputs_sha256']==ar['application_inputs_sha256']==app['application_inputs_sha256']
assert sha(Q/'application-review.json')==contract['application_review_sha256']
assert sha(Q/'apply_candidate.py')==ar['application_script_sha256']==app['application_script_sha256']
assert ar['changes']==app['changes'] and len(app['changes'])==27
assert app['status']=='applied-awaiting-fresh-main-audit' and app['goal_status']=='active'
assert (app['source_count'],app['new_modules'],app['replaced_module_sources'],app['stages'])==(130,11,0,116)
cohort=read(R/contract['source_cohort']['path'])
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').glob('*.lean'))]}
assert current==app['source_sha256']==cohort['sources']
assert {n for n,h in bm['source_sha256'].items() if current[n]!=h}=={'Concise.lean'}
assert len(current)==130 and len(current.keys()-bm['source_sha256'].keys())==11
assert sha(R/'scripts/check_concise.py')==app['checker_sha256']==ai['checker_candidate']['sha256']
assert sha(R/'scripts/check_foundation_core.py')==app['foundation_checker_sha256']==ai['foundation_checker_candidate']['sha256']
assert contract['new_stage_targets']=={x['stage']:x['target'] for x in ai['sources']}
assert contract['expected_application_writes']==27 and contract['expected_stage_count']==116 and contract['expected_current_links']==42
raw=read(R/contract['old_raw_comparison']['path']);assert raw['status']=='passed' and len(raw['rows'])==raw['variant_rows']==4339
oldowned={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json') if r['module']=='Concise' or r['module'].startswith('Concise.')}
assert {r['name'] for r in raw['rows']}==oldowned.keys()
for r in raw['rows']:
 assert r['old_name']==r['name'] and r['old_owner']==r['canonical_owner']==oldowned[r['name']]['module']
 assert all(r[k] is True for k in ['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'])
def expectations(value,contracts):
 for c in contracts:
  v=value
  for k in c['path']:v=v[k]
  assert v==c['equals'],c['path']
audit=read(R/contract['canonical_audit_run']['path']);expectations(audit,contract['canonical_run_expectations'])
assert '-DwarningAsError=true' in audit['command'] and audit['inputs_sha256']==contract['canonical_audit_inputs']['sha256']
assert Path(contract['canonical_audit_inputs']['path']).name=='inputs.json'
expectations(read(R/contract['old_preservation']['path']),contract['preservation_expectations'])
rr=read(R/contract['old_raw_comparison_run']['path']);assert rr['exit_code']==0 and rr['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in rr['command']
assert rr['inputs_sha256']==contract['old_raw_comparison_inputs']['sha256']
report={'status':'passed','unresolved':[],'reviewed_helpers':{n:sha(W/n) for n in sorted(helpers)},'workflow_contract_sha256':sha(W/'workflow-contract.json'),
 'application_inputs_sha256':sha(Q/'application-inputs.json'),'application_review_sha256':sha(Q/'application-review.json'),'application_result_sha256':sha(Q/'application-result.json'),
 'static_review':{'path':'verification/work-native-geometry/core-reviews/native-workflow-static-review.json','sha256':sha(Q/'core-reviews/native-workflow-static-review.json')},
 'documentation_supplement':{'path':'verification/work-native-geometry/core-reviews/native-workflow-documentation-supplement.json','sha256':sha(Q/'core-reviews/native-workflow-documentation-supplement.json')},
 'reviewer_sha256':sha(Path(__file__)),'review_scope':['All six exact helper sources reviewed read-only, with final O05/O07 corrections and seven complete preserved packages rehashed.','Ready contract differs from the reviewed packages-fixed draft only in readiness, exact completed application records and explicit execution boundary.','The exact applied27-write source/checker/stage integration and independent application review are verified, with130 current source hashes and only umbrella changes among the old119 sources.','All-old4339 raw type/body/universe/kind/metadata/owner guarantees are checked directly; canonical strict audit and raw-comparison inputs lineages are pinned.','Ledger mutation remains restricted to report hashes/timestamps, with35/136/3 and695 statuses unchanged. Finalization is exactly49 metadata outputs and42 linked top manifests, and freshness replays those bytes.','The workflow still requires successful fresh complete main130 and isolated foundation14 reports before input sealing; this review does not substitute for either running audit.','No workflow function, main write, original write, build or duplicate audit was executed by this review.'],
 'main_audit_completion_claimed':False,'foundation_audit_completion_claimed':False,'workflow_executed':False,'main_files_written':False,'original_files_written':False}
out=W/'independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(str(out));print(sha(out))
