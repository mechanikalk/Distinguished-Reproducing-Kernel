from pathlib import Path
import argparse,json,hashlib,shutil
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];W=R/'verification/work-native-specification-assembly';M=R/'verification/work-native-kernel-return/mapping/next-finite-expansion-review';K=Z/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
ap=argparse.ArgumentParser();ap.add_argument('--merge-review',required=True);args=ap.parse_args();review=Path(args.merge_review)
assert read(D/'Audit-result.json')['exit_code']==0 and read(D/'routes.json')['status']=='passed'
assert 'passed' in read(M/'source-scope-independent-review.json')['status'] and 'passed' in read(review)['status']
for p in [M/'source-scope-independent-review.json',review,Z/'core-review/independent-core-review.json',Z/'core-review/core-direction-supplement.json']:
 assert not read(p).get('unresolved',[])
for p,h in read(D/'inputs.json')['files'].items():assert sha(Path(p))==h,p
assert not K.exists();K.mkdir();origins={}
def put(source,rel):
 t=K/rel;assert not t.exists();t.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(source,t);assert sha(t)==sha(source);origins[rel]=str(source.relative_to(R))
co=read(Z/'prototype-source-cohort.json');assert len(co['modules'])==10
for r in co['modules']:
 for kind in ['source','artifact']:
  p=R/r[kind];assert sha(p)==r[kind+'_sha256'];put(p,'candidate/'+p.name)
for p in [W/'NativeSpecificationAssembly.lean',W/'NativeSpecificationAssembly.olean']:put(p,'auxiliary/'+p.name)
for p in sorted(Z.rglob('*')):
 if p.is_file() and not p.is_relative_to(K) and '__pycache__' not in p.parts:put(p,'evidence/'+str(p.relative_to(Z)))
for p in sorted(W.rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts:put(p,'auxiliary-evidence/'+str(p.relative_to(W)))
for p in sorted(M.rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts:put(p,'independent-reviews/'+str(p.relative_to(M)))
if not review.is_relative_to(M):put(review,'independent-reviews/'+review.name)
summary={'status':'passed-private-native-finite-expansion-and-external-specification-assembly','prototype_source_modules':10,'auxiliary_source_modules':1,'auxiliary_module':'NativeSpecificationAssembly','prototype_owned_declarations':185,'auxiliary_owned_declarations':8,'combined_owned_declarations':193,'combined_owned_theorems':107,'core_source_modules':4,'core_owned_declarations_empty_axioms':63,'core_theorems':19,'full_dependency_nodes':21438,'all_owned_gates':193,'context_bearing_owners':38,'fixed_provider_owners':13,'fixed_independent_owners':180,'selected_routes':60,'ordinary_routes':27,'contextual_routes':33,'auxiliary_selected_routes':7,'literal_source_headers':120,'known_historical_supplier_inventory':323,'actually_imported_historical_theorems':263,'configured_historical_modules':12,'actually_imported_historical_modules':10,'source_cohort_sha256':sha(Z/'prototype-source-cohort.json'),'audit_result_sha256':sha(D/'Audit-result.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'routes_sha256':sha(D/'routes.json'),'source_scope_review_sha256':sha(M/'source-scope-independent-review.json'),'merge_review_sha256':sha(review),'core_review_sha256':sha(Z/'core-review/independent-core-review.json'),'core_direction_review_sha256':sha(Z/'core-review/core-direction-supplement.json'),'parent155_manifest_sha256':sha(R/'verification/native-kernel-return-canonical-checkpoint/manifest.json'),'scope':read(D/'routes.json')['scope'],'main_integrated':False,'main_files_written':False,'original_files_written':False,'goal_status':'active'}
(K/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');files={str(p.relative_to(K)):sha(p) for p in sorted(K.rglob('*')) if p.is_file()}
manifest={'status':'passed-private-native-finite-expansion-and-auxiliary-assembly-checkpoint','summary_sha256':sha(K/'summary.json'),'complete10_prototype_and1_auxiliary_sources_artifacts_included':True,'new_owned_declarations':193,'prototype_owned_declarations':185,'auxiliary_owned_declarations':8,'core_owned_declarations_empty_axioms':63,'selected_routes':60,'ordinary_routes':27,'diagnostic_routes':33,'all_owned_gates':193,'context_bearing_owners':38,'source_cohort_sha256':sha(Z/'prototype-source-cohort.json'),'files':files,'file_count':len(files),'source_origins':origins,'main_integrated':False,'main_files_written':False,'original_files_written':False}
(K/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest':str(K/'manifest.json'),'manifest_sha256':sha(K/'manifest.json'),'summary_sha256':sha(K/'summary.json'),'files':len(files)},indent=2))
