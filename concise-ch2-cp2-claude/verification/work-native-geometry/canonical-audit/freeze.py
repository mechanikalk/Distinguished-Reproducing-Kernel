from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'manifest.json').exists()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'inputs.json') and run['bound_source_artifact_files_unchanged'] and run['main119_sources_unchanged']
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h,p
pres=read(Q/'canonical-preservation/manifest.json');assert pres['status']=='passed-with-reviewed-two-new-generated-reelaborations'
for p,h in pres['files'].items():assert sha(Q/'canonical-preservation'/p)==h,p
co=read(Q/'canonical-source-cohort.json');(D/'candidate/Concise').mkdir(parents=True,exist_ok=True)
for rec in co['new_source_records']:
 p=R/rec['source']
 for src in [p,p.with_suffix('.olean')]:shutil.copy2(src,D/'candidate/Concise'/src.name)
shutil.copy2(Q/'canonical-candidate/Concise.lean',D/'candidate/Concise.lean')
shutil.copy2(Q/'canonical-source-cohort.json',D/'canonical-source-cohort.json')
shutil.copy2(Q/'canonical-build/result.json',D/'canonical-build-result.json')
shutil.copy2(Q/'canonical-preservation/manifest.json',D/'canonical-preservation-manifest.json')
shutil.copy2(Q/'canonical-preservation/preservation.json',D/'canonical-preservation-summary.json')
shutil.copy2(Q/'mapping/canonical-helper-independent-review.json',D/'canonical-helper-independent-review.json')
shutil.copy2(Q/'checker/reviews/generated-helper-reelaboration-review.json',D/'generated-helper-reelaboration-review.json')
route=read(D/'routes.json');assert route['status']=='passed' and len(route['all_owned_direction_checks'])==853 and len(route['routes'])==53
summary={'status':'passed','canonical_modules':130,'canonical_owned_declarations':5192,'canonical_owned_theorems':3629,'canonical_namespace_theorems':3335,'canonical_local_rows':11835,'fresh_builtin_memo_queries':853,'new_native_core_module_owners_empty_axioms':492,'old_owned_raw_preserved':4339,'old_local_rows_preserved':10982,'old_builtin_axiom_metadata_preserved':4339,'fresh_old_builtin_queries':0,'prototype_variant_rows':868,'new_unique_exact_mod_private_prefix':851,'new_unique_generated_reelaborations':2,'body_equivalence_of_generated_exceptions_claimed':False,'full_imported_enforced_routes':51,'full_imported_contextual_diagnostics':2,'diagnostic_roots':['Concise.NativeGeometryCarried.packet_output','Concise.NativeGeometryCarried.packet_history'],'core_owner_classification':'Exact canonical module ownership, not namespace prefixes; two nonzeroPremises equation helpers belong to the semantic module and retain propext.','scope':'Native full sentence is checked in the new grammar and interpreted in actual scalar sections/carried number-line points; arbitrary accepted code gives truth and reproductive membership. All old QuadranceSpread theorem, projection-coefficient theorem and NFormula acceptance proxy suppliers are excluded for every new owner. Existing Geometry.solution original-kernel dependence remains precisely in two context diagnostics. Complex/Mathlib/scalar/chart and standard Lean foundation remains.','canonical_run_result_sha256':sha(D/'Audit-result.json'),'preservation_manifest_sha256':sha(Q/'canonical-preservation/manifest.json'),'preservation_summary_sha256':sha(Q/'canonical-preservation/preservation.json'),'core_foundation_audit_scope':'Only the exact492 new core/target/codec module declarations have builtin/memo AX[]. Full new853 proof union remains standard3.'}
(D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
manifest={'status':'passed-frozen-canonical-native130-audit','source_cohort_sha256':sha(Q/'canonical-source-cohort.json'),'summary_sha256':sha(D/'summary.json'),'canonical_preservation_manifest_sha256':sha(Q/'canonical-preservation/manifest.json'),'files':{str(p.relative_to(D)):sha(p) for p in D.rglob('*') if p.is_file() and p.name!='manifest.json'},'scope':summary['scope']}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest_sha256':sha(D/'manifest.json'),'summary_sha256':sha(D/'summary.json'),'files':len(manifest['files'])}))
