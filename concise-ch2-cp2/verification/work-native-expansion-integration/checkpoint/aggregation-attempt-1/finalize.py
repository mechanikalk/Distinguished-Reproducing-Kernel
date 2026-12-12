from pathlib import Path
from collections import Counter
import hashlib,json
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'canonical-audit';V=T/'canonical-preservation';M=T/'actual-main155-preservation';F=R/'verification/native-kernel-return-canonical-checkpoint';P=R/'verification/work-native-finite-expansions/checkpoint'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
def run_ok(d,name):
 r=read(d/name);assert r['exit_code']==0 and '-DwarningAsError=true' in r['command'];assert r['inputs_sha256']==sha(d/'inputs.json');assert r.get('bound_inputs_unchanged',r.get('bound_sources_artifacts_unchanged'))
 for p,h in read(d/'inputs.json')['files'].items():assert sha(Path(p))==h,p
 return r
run_ok(D,'Audit-result.json');run_ok(V,'old-frozen155-result.json');run_ok(V,'prototype-result.json');run_ok(M,'old-main-result.json')
checks={}
for label,base,name,count,raw in [('old_frozen155',V,'old-frozen155-comparison.json',5926,True),('old_actual_main155',M,'old-main-comparison.json',5926,True),('prototype193',V,'prototype-comparison.json',193,False)]:
 x=read(base/name);assert x['status']=='passed' and len(x['rows'])==count
 for r in x['rows']:
  assert r['passed'] and all(r[k] for k in ['private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch']),r['name']
  if raw:assert r['raw_type_equal'] and r['raw_body_equal']
 checks[label]={'path':str(base/name),'sha256':sha(base/name),'rows':count,'raw_type_equal_count':sum(r['raw_type_equal'] for r in x['rows']),'raw_body_equal_count':sum(r['raw_body_equal'] for r in x['rows']),'all_passed':True}
raw=read(D/'local-references-raw.json');local={r['name']:r for r in raw};oldrows=read(M/'main-local-references-raw.json');assert len(oldrows)==12569
keys=['name','module','kind','body_available','type_references','body_references']
for r in oldrows:assert {k:r[k] for k in keys}==local[r['name']],r['name']
old={r['name']:r for r in oldrows if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(old)==5926 and all(r['axioms_audited'] for r in old.values())
owners=read(D/'owned-contract.json');assert len(owners)==193 and not set(old)&set(owners)
proto=read(P/'evidence/audit/owned-axioms.json')['rows'];expected=read(D/'expected-inventory.json');assert len(proto)==len(expected)==193
# Private module-prefix relocation is the sole name change already enforced by the compiled comparator.
by_old={r['old_name']:r['name'] for r in read(V/'prototype-comparison.json')['rows']}
for r in proto:assert sorted(r['builtin_axioms'])==owners[by_old[r['name']]]['axioms']
combined=read(D/'combined-owned-axiom-metadata.json');assert len(combined)==6119
for n,r in old.items():assert {k:combined[n][k] for k in ['module','kind','axioms']}=={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['axioms'])}
main=read(M/'main-audit.json');assert main['status']=='passed' and len(main['source_sha256'])==155
co=read(T/'canonical-source-cohort.json');assert set(co['sources'])-set(main['source_sha256'])=={r['source'] for r in co['new_source_records']}
for n,h in main['source_sha256'].items():assert sha(R/n)==h and (n=='Concise.lean' or co['sources'][n]==h)
# Retain old axiom provenance precisely: fresh main155 queries plus exact raw proof preservation.
combined_actual={n:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['axioms']),'axiom_source':'fresh completed main155 builtin/memo metadata; separate exact raw5926 preservation against canonical166; not queried again here'} for n,r in old.items()}
combined_actual.update({n:dict(r,axiom_source='fresh canonical166 builtin and memo') for n,r in owners.items()});write(D/'combined-actual-main-owned-axiom-metadata.json',combined_actual)
census=read(D/'census-final.json');routes=read(D/'routes.json');assert census['owned_declarations']==6119 and census['concise_modules']==166 and routes['route_count']==60
oldpres={'status':'passed','old_owned_count':5926,'raw_statement_body_universe_kind_metadata_owner_exact':True,'old_axiom_metadata_exact':True,'old_local_graph_rows_exact':12569,'fresh_old_axiom_queries':0,'baseline':'actual completed155 proof build and fresh main155 audit; metadata checkpoint finalization is separately bound if supplied','old_main_audit_sha256':sha(M/'main-audit.json'),'actual_main_comparison':checks['old_actual_main155'],'frozen155_comparison':checks['old_frozen155']}
pres={'status':'passed','old_owned_raw_exact':5926,'old_local_graph_rows_exact':12569,'all_prototype_types_universes_kinds_metadata_preserved':True,'all_prototype_axiom_sets_preserved':True,'all_prototype_bodies_preserved_modulo_private_module_prefix_only':True,'prototype_variant_rows':193,'actual_new_owned_declarations':193,'shared_old_declarations':0,'exceptions':[],'retired_declarations':[],'owner_changes_beyond_module_prefix':[],'checks':checks,'scope':'Z10 native finite-expansion development plus separately labelled W1 external Specification assembly. No joint encoded Specification member or foundational closure claim.'}
write(V/'old-owned-preservation.json',oldpres);write(V/'preservation.json',pres);write(D/'actual-main-global-reference-comparison.json',{'status':'passed','old_local_graph_rows_exact':12569,'actual_main_raw_sha256':sha(M/'main-local-references-raw.json'),'canonical_raw_sha256':sha(D/'local-references-raw.json'),'old_rows_removed':[],'old_rows_changed':[],'new_rows':193})
ax=read(D/'owned-axioms.json')['rows'];summary={'status':'passed','canonical_modules':166,'owned_declarations':6119,'owned_theorems':4121,'namespace_theorems':3772,'local_graph_rows':12762,'new_source_modules':11,'prototype_groups':{'native_finite_expansion_modules':10,'external_specification_assembly_modules':1},'fresh_builtin_memo_queries':193,'fresh_new_owned_queries':193,'fresh_shared_old_queries':0,'new_owned_theorems':sum(r['kind']=='theorem' for r in ax),'core_owned_declarations':63,'core_owned_theorems':19,'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in ax)),'old_owned_raw_preserved':5926,'full_imported_enforced_routes':27,'contextual_diagnostics':33,'selected_routes':60,'all_owned_route_gates':193,'contextual_owner_count':38,'auxiliary_assembly_selected_routes':7,'source_headers':120,'prototype_to_canonical_raw_exceptions':[],'old_main_to_canonical_raw_exceptions':[],'main_files_written':False,'original_files_written':False,'completed_main155_metadata_checkpoint_claimed':False,'scope':pres['scope']}
write(T/'summary.json',summary);print(json.dumps(summary,indent=2))
