"""Seal the private metadata contract after reviewed application, before fresh audit inputs."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';D=T/'mapping';W=D/'workflow';B=R/'verification/native-finite-expansion-baseline';A=R/'verification/native-finite-expansion-canonical-checkpoint';P=R/'verification/native-finite-expansion-preservation-checkpoint';K=R/'verification/native-finite-expansion-checker-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rec=lambda p:{'path':str(p.relative_to(R)),'sha256':sha(p)}
out=W/'workflow-contract.json';assert not out.exists()
c=read(W/'workflow-contract-canonical-fixed.json');app=read(T/'application-result.json');ar=read(T/'application-review.json');inputs=read(T/'application-inputs.json')
assert app['status']=='applied-awaiting-fresh-main-audit' and app['goal_status']=='active'
assert (app['source_count'],app['stages'],app['new_modules'],app['replaced_module_sources'])==(166,152,11,0)
assert ar['status']=='passed' and ar['unresolved']==[] and ar['changes']==app['changes'] and len(app['changes'])==27
assert ar['application_inputs_sha256']==app['application_inputs_sha256']==sha(T/'application-inputs.json')
assert ar['application_script_sha256']==app['application_script_sha256']==sha(T/'apply_candidate.py')
assert inputs['baseline_manifest_sha256']==c['baseline_manifest_sha256']==sha(B/'manifest.json')
assert app['source_sha256']==read(T/'canonical-source-cohort.json')['sources']
assert {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}==app['source_sha256']
for m in inputs['package_manifests']:
 p=R/m['path'];assert sha(p)==m['sha256']
 for n,h in read(p)['files'].items():assert sha(p.parent/n)==h
c.update(ready=True,pending=[],application_inputs_sha256=sha(T/'application-inputs.json'),application_review_sha256=sha(T/'application-review.json'),application_result=rec(T/'application-result.json'),package_manifests=inputs['package_manifests'],
 canonical_graph=rec(A/'local-references-raw.json'),canonical_axioms=rec(A/'owned-axioms.json'),canonical_census=rec(A/'census.json'),canonical_audit_run=rec(A/'Audit-result.json'),canonical_audit_inputs=rec(A/'inputs.json'),
 old_preservation=rec(P/'old-owned-preservation.json'),old_raw_comparison=rec(P/'actual-main155/old-main-comparison.json'),old_raw_comparison_run=rec(P/'actual-main155/old-main-result.json'),old_raw_comparison_inputs=rec(P/'actual-main155/inputs.json'),
 checker_contract=rec(K/'native-finite-expansion-final-contract.json'),ready_top=rec(D/'integration-native-finite-expansion-ready.json'))
c['canonical_run_expectations']=[{'path':[k],'equals':v} for k,v in {'exit_code':0,'bound_sources_artifacts_unchanged':True,'main155_sources_unchanged':True,'all_actual_imported_modules_bound':True}.items()]
c['preservation_expectations']=[{'path':[k],'equals':v} for k,v in {'status':'passed','old_owned_count':5926,'raw_statement_body_universe_kind_metadata_owner_exact':True,'old_axiom_metadata_exact':True,'old_local_graph_rows_exact':12569,'fresh_old_axiom_queries':0,'old_main_audit_sha256':read(B/'manifest.json')['main_report_sha256']}.items()]
for key,expectations in [('canonical_audit_run','canonical_run_expectations'),('old_preservation','preservation_expectations')]:
 data=read(R/c[key]['path'])
 for e in c[expectations]:
  v=data
  for k in e['path']:v=v[k]
  assert v==e['equals']
c['execution_boundary']='Exact applied166 source/checker and independently reviewed application bound. This contract is ready for independent workflow review; seal_inputs still requires terminal fresh main166/foundation28 audits with unchanged sources. No audit completion is claimed here.'
out.write_text(json.dumps(c,indent=2)+'\n');print(sha(out))
