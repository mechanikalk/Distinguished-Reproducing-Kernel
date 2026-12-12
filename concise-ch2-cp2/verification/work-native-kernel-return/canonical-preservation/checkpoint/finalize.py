from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];A=Y/'canonical-audit-v3';P=Y/'checkpoint';B=R/'verification/native-kernel-return-baseline'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inputs=read(D/'inputs.json')
for p,h in inputs['files'].items():assert sha(Path(p))==h,p
oldrun=read(D/'old-main-result.json');prun=read(D/'prototype-result.json')
assert oldrun['exit_code']==0 and oldrun['bound_inputs_unchanged'] and oldrun['inputs_sha256']==sha(D/'inputs.json')
assert prun['exit_code']==1 and prun['bound_inputs_unchanged'] and prun['inputs_sha256']==sha(D/'inputs.json')
old=read(D/'old-main-comparison.json');prototype=read(D/'prototype-comparison.json')
assert old['status']=='passed' and len(old['rows'])==5519 and all(r['passed'] and r['raw_type_equal'] and r['raw_body_equal'] and r['owner_matches_branch'] for r in old['rows'])
assert prototype['status']=='failed' and len(prototype['rows'])==409
shared_names={'Concise.NativeGeometrySemantics.ContextHolds.eq_1':'NativeKernelReturnProblemMeaning','Concise.NativeIdealSemantics.EqHolds.eq_1':'NativeKernelReturnMeaning'}
assert {r['name'] for r in prototype['rows'] if not r['passed']}==set(shared_names)
flags=['private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal']
assert all(all(r[k] for k in flags) for r in prototype['rows'])
oldby={r['name']:r for r in old['rows']};new=read(A/'owned-contract.json');shared=read(A/'shared-owned-contract.json');protoax={r['name']:r for r in read(P/'evidence/audit/owned-axioms.json')['rows']};fresh={r['name']:r for r in read(A/'owned-axioms.json')['rows']+read(A/'shared-owned-axioms.json')['rows']}
assert len(new)==407 and set(shared)==set(shared_names) and len(fresh)==409
shared_report={}
for r in prototype['rows']:
 n=r['name'];source=protoax[r['old_name']];assert sorted(source['builtin_axioms'])==sorted(fresh[n]['builtin_axioms'])==sorted(fresh[n]['memoized_axioms'])
 assert source['kind']==fresh[n]['kind']
 if n in shared_names:
  assert r['old_owner']==shared_names[n] and r['canonical_owner']=='Concise.NativeCompanionMeaning' and not r['owner_matches_branch']
  assert r['raw_type_equal'] and r['raw_body_equal'] and oldby[n]['passed'] and oldby[n]['canonical_owner']==r['canonical_owner']
  shared_report[n]=dict(r,classification='raw-exact prototype duplicate of existing main140 generated equation',classification_passed=True,actual_new_declaration=False,existing_main_owner_preserved=True,axioms=sorted(fresh[n]['builtin_axioms']),fresh_builtin_memo_equal=True)
 else:
  assert r['passed'] and r['owner_matches_branch'] and n in new
co=read(Y/'canonical-source-cohort.json');stems=[m.removeprefix('Concise.') for m in co['new_modules']]
source_rows=[]
for stem in stems:
 before=P/'candidate'/f'{stem}.lean';after=Y/'canonical-candidate/Concise'/f'{stem}.lean'
 expected=re.sub(r'(?m)^import ('+'|'.join(stems)+r')$',lambda m:'import Concise.'+m.group(1),before.read_text())
 assert expected==after.read_text(),stem
 source_rows.append({'module':'Concise.'+stem,'prototype_source_sha256':sha(before),'canonical_source_sha256':sha(after),'only_import_prefixes_changed':True})
base=read(B/'manifest.json');assert len(base['source_sha256'])==140
for p,h in base['source_sha256'].items():
 assert sha(R/p)==h,p
 if p!='Concise.lean':assert co['sources'][p]==h and sha(Y/'canonical-candidate'/p)==h
new_umbrella=(Y/'canonical-candidate/Concise.lean').read_text();stripped=''.join(line for line in new_umbrella.splitlines(keepends=True) if line.strip() not in {'import '+m for m in co['new_modules']})
assert stripped==(R/'Concise.lean').read_text().replace('\n/-!', '\n\n/-!', 1)
graph=read(A/'global-reference-comparison.json');assert graph['status']=='passed' and graph['old_local_graph_rows_exact']==12162 and not graph['old_rows_changed'] and not graph['old_rows_removed']
oldraw={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')};combined=read(A/'combined-owned-axiom-metadata.json')
for n in oldby:assert oldraw[n]['axioms_audited'] and sorted(oldraw[n]['axioms'])==combined[n]['axioms']
old_report={'status':'passed','old_owned_count':5519,'raw_statement_body_universe_kind_metadata_owner_exact':True,'old_axiom_metadata_exact':True,'old_local_graph_rows_exact':12162,'fresh_old_axiom_queries':2,'old_axiom_metadata_reused_without_fresh_query':5517,'fresh_old_axiom_query_names':sorted(shared_names),'old_raw_comparison_sha256':sha(D/'old-main-comparison.json'),'old_raw_result_sha256':sha(D/'old-main-result.json'),'canonical_graph_comparison_sha256':sha(A/'global-reference-comparison.json')}
report={'status':'passed','classification':'exact-shared-owner-classification','old_owned_raw_preserved':5519,'old_owned_raw_exact':5519,'old_local_graph_rows_exact':12162,'all_prototype_types_universes_kinds_metadata_preserved':True,'all_prototype_axiom_sets_preserved':True,'old_local_rows_preserved':12162,'prototype_variant_rows':409,'unique_new_owners':407,'shared_existing_old_owners':2,'new_body_exceptions':[],'type_or_body_equivalence_relaxations':[],'prototype_private_prefix_type_body_universe_kind_metadata_preserved':True,'all407_new_owner_relocations_exact':True,'shared2_raw_type_body_exact':True,'shared2_original_main_owner_preserved':True,'fresh_new_axiom_queries':407,'fresh_shared_old_axiom_queries':2,'all409_axioms_equal_to_prototype':True,'source_import_only_rows':source_rows,'existing_source_changes':['Concise.lean'],'umbrella_text_change':'Exactly15 new imports plus one blank line before the unchanged module documentation','original_owner_predicate_attempt_preserved_failed':True,'failed_prototype_comparison_sha256':sha(D/'prototype-comparison.json'),'failed_prototype_result_sha256':sha(D/'prototype-result.json'),'independent_shared_classification':{'path':str(Y/'mapping/prototype-overlap-classification.json'),'sha256':sha(Y/'mapping/prototype-overlap-classification.json')},'canonical_audit_result_sha256':sha(A/'Audit-result.json'),'old_raw_exact_rows_sha256':sha(D/'old-main-comparison.json'),'scope':'No raw proof-body exception. The prototype contained two already-existing generated equations; their exact expressions and existing main owner remain unchanged. The original strict all-new-owner predicate remains recorded as failed.'}
for name,data in [('shared-prototype-owner-contract.json',shared_report),('old-owned-preservation.json',old_report),('preservation.json',report)]:
 (D/name).write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(report,indent=2))
