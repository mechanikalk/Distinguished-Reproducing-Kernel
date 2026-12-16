"""Pin the reviewed canonical166 candidate; write private inputs only."""
from pathlib import Path
import hashlib,json
T=Path(__file__).resolve().parent;R=T.parents[1];B=R/'verification/native-finite-expansion-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rel=lambda p:str(p.relative_to(R));pin=lambda p:{'path':rel(p),'sha256':sha(p)}
assert not (T/'application-inputs.json').exists()
cohort_path=T/'canonical-source-cohort.json';cohort=read(cohort_path);baseline=read(B/'manifest.json')
assert sha(B/'manifest.json')=='ae24961bb52ebaca7fcc27a39171d0dc7e10e91f16e17c55f35e6df988a158fc'
assert {rel(p):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}==baseline['source_sha256']
assert (cohort['before_sources'],cohort['source_count'],len(cohort['new_source_records']))==(155,166,11)
review_path=T/'mapping/checker-review/final-independent-review.json';review=read(review_path)
assert review['status']=='passed' and review['unresolved']==[] and review['ready_for_main_application'] is True
checker=T/'checker/check_concise.py';foundation=T/'checker/check_foundation_core.py'
assert sha(checker)==review['reviewed_checker_sha256'] and sha(foundation)==review['reviewed_foundation_checker_sha256']
top=T/'mapping/integration-native-finite-expansion-ready.json';topdata=read(top);assert topdata['ready'] and topdata['pending']==[]
assert topdata['source_sha256']=={r['target']:r['sha256'] for r in cohort['new_source_records']}
packages=[R/'verification'/f'native-finite-expansion{x}-checkpoint/manifest.json' for x in ['', '-canonical','-preservation','-checker']]
evidence={}
for p in packages:
 evidence[rel(p)]=sha(p)
 for name,digest in read(p)['files'].items():
  f=p.parent/name;assert f.resolve().is_relative_to(p.parent.resolve()) and not f.is_symlink() and sha(f)==digest,f
  evidence[rel(f)]=digest
for p in [Path(__file__),T/'apply_candidate.py',T/'run_main_audit.py',T/'run_foundation_audit.py',cohort_path,T/'build/result.json',T/'build/inputs.json',review_path,checker,foundation,top]:evidence[rel(p)]=sha(p)
A=R/'verification/native-finite-expansion-canonical-checkpoint';P=R/'verification/native-finite-expansion-preservation-checkpoint';canonical_path=A/'summary.json';preservation_path=P/'preservation.json';canonical=read(canonical_path);preservation=read(preservation_path)
assert canonical['status']=='passed' and canonical['canonical_modules']==166 and canonical['old_owned_raw_preserved']==5926
assert canonical['fresh_new_owned_queries']==193 and canonical['fresh_shared_old_queries']==0
assert preservation['old_owned_raw_exact']==5926 and preservation['old_local_graph_rows_exact']==12569
assert preservation['all_prototype_types_universes_kinds_metadata_preserved'] and preservation['all_prototype_axiom_sets_preserved']
assert review['old_route_records_replayed']==1032 and review['old_native_datum_owner_gates_preserved']==327 and review['old_native_kernel_owner_gates_preserved']==409
checks=[{'path':rel(T/'build/result.json'),'equals':{'status':'passed-private-canonical166-strict-build','all166sources_and_current155sources_unchanged':True,'bound_parent_artifacts_unchanged':True}},
 {'path':rel(canonical_path),'equals':{k:canonical[k] for k in ['status','canonical_modules','owned_declarations','owned_theorems','namespace_theorems','local_graph_rows','fresh_builtin_memo_queries','old_owned_raw_preserved','full_imported_enforced_routes','contextual_diagnostics']}},
 {'path':rel(preservation_path),'equals':{k:preservation[k] for k in ['status','old_owned_raw_exact','old_local_graph_rows_exact','all_prototype_types_universes_kinds_metadata_preserved','all_prototype_axiom_sets_preserved','actual_new_owned_declarations','shared_old_declarations']}},
 {'path':rel(review_path),'equals':{'status':'passed','unresolved':[],'old_route_records_replayed':1032,'old_native_datum_owner_gates_preserved':327,'old_native_kernel_owner_gates_preserved':409,'ready_for_main_application':True}}]
for check in checks:
 d=read(R/check['path']);assert all(d[k]==v for k,v in check['equals'].items())
inputs={'ready':True,'pending':[],'baseline_manifest_sha256':sha(B/'manifest.json'),'baseline_main_report_sha256':baseline['main_report_sha256'],'checker_before_sha256':sha(B/'scripts/check_concise.py'),'foundation_checker_before_sha256':sha(B/'scripts/check_foundation_core.py'),'umbrella_before_sha256':baseline['source_sha256']['Concise.lean'],
 'source_cohort':pin(cohort_path),'sources':cohort['new_source_records'],'umbrella_candidate':pin(T/'candidate/Concise.lean'),'checker_candidate':pin(checker),'foundation_checker_candidate':pin(foundation),'checker_review':rel(review_path),
 'scope':topdata['scope'],'top_manifest':{'source':rel(top),'target':'verification/integration-native-finite-expansion.json','sha256':sha(top)},'candidate_audit':rel(canonical_path),'package_manifests':[pin(p) for p in packages],'required_evidence_checks':checks,'evidence':evidence,'goal_status':'active','fresh_main_and_foundation_audits_required':True}
(T/'application-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
print(json.dumps({'status':'ready-for-application-dry-run','sources':len(inputs['sources']),'evidence_files':len(evidence),'inputs_sha256':sha(T/'application-inputs.json')}))
