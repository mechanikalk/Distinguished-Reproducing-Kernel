"""Pin the frozen166 evidence and exact bounded checker; no main writes."""
from pathlib import Path
from collections import defaultdict
import hashlib,json,os,re
D=Path(__file__).resolve().parent;T=D.parent;R=T.parents[1];A=R/'verification/native-finite-expansion-canonical-checkpoint';P=R/'verification/native-finite-expansion-preservation-checkpoint';B=R/'verification/native-finite-expansion-baseline';Z=R/'verification/native-finite-expansion-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());out=D/'native-finite-expansion-final-contract.json';assert not out.exists()
manifests={A:'fd243926d2628d68295853187289ee81f6f7bc4aa4531426f039d837e23779db',P:'694bd3244829374820fad01e3d7a1cbb12a9ba5c5bd18db4a47cb008a59de15b',B:'ae24961bb52ebaca7fcc27a39171d0dc7e10e91f16e17c55f35e6df988a158fc',Z:'d9fa6fffbd1154b76dcd3ca688e9c0dc67acd22ef202299f300189344d899075'}
for directory,h in manifests.items():
 assert sha(directory/'manifest.json')==h
 for rel,want in read(directory/'manifest.json')['files'].items():
  p=directory/rel;assert p.resolve().is_relative_to(directory.resolve()) and not p.is_symlink() and sha(p)==want,rel
base=read(B/'manifest.json');privatebase=read(D/'baseline/manifest.json');assert base['source_sha256']==privatebase['sources'] and base['main_report_sha256']==privatebase['main_report_sha256']
for rel,h in privatebase['files'].items():assert sha(D/'baseline'/rel)==h,rel
for name in ['check_concise.py','check_foundation_core.py']:assert sha(D/'baseline'/name)==sha(B/'scripts'/name)
assert sha(D/'baseline/concise-audit.json')==sha(B/'verification/concise-audit.json') and sha(D/'baseline/concise-dependencies-raw.json')==sha(B/'verification/concise-dependencies-raw.json')
cohort=read(T/'canonical-source-cohort.json');sources=cohort['sources'];assert len(sources)==cohort['source_count']==166 and len(cohort['new_modules'])==11 and len(cohort['new_source_records'])==11
assert {p for p,h in base['source_sha256'].items() if sources[p]!=h}=={'Concise.lean'} and set(sources)-base['source_sha256'].keys()=={v['target'] for v in cohort['new_source_records']}
leaves={m.removeprefix('Concise.') for m in cohort['new_modules']}
for row in cohort['new_source_records']:
 proto=R/row['prototype_source'];target=R/row['source'];assert sha(proto)==row['prototype_source_sha256'] and sha(R/row['prototype_artifact'])==row['prototype_artifact_sha256'];assert sha(target)==row['sha256']==sources[row['target']]
 expected=re.sub(r'^import ([^\n]+)$',lambda m:'import '+' '.join('Concise.'+x if x in leaves else x for x in m[1].split()),proto.read_text(),flags=re.M);assert target.read_text()==expected,row['target']
for rel,h in sources.items():assert sha(T/'candidate'/rel)==h,rel
build=read(T/'build/result.json');assert build['status']=='passed-private-canonical166-strict-build' and build['all166sources_and_current155sources_unchanged'] and build['bound_parent_artifacts_unchanged'];assert build['inputs_sha256']==sha(T/'build/inputs.json') and len(build['results'])==12
for r in build['results']:
 assert r['exit_code']==0 and '-DwarningAsError=true' in r['command'];src=T/'candidate'/(r['module'].replace('.','/')+'.lean');assert sha(src)==r['source_sha256'] and sha(src.with_suffix('.olean'))==r['artifact_sha256']
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['main155_sources_unchanged'] and run['all_actual_imported_modules_bound'];assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(A/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
owned=read(A/'owned-contract.json');fresh=read(A/'owned-axioms.json');assert fresh['status']=='passed' and fresh['owned_count']==len(owned)==len(fresh['rows'])==193 and set(owned)=={r['name'] for r in fresh['rows']}
for r in fresh['rows']:
 assert r['equal'] and r['builtin_axioms']==r['memoized_axioms'];assert owned[r['name']]=={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])}
assert read(A/'shared-owned-contract.json')=={} and read(A/'shared-owned-axioms.json')['rows']==[]
core_modules={'Concise.'+x for x in ['NativeAdjointKernelCore','NativeFiniteSumCore','NativeExpansionCore','NativeFiniteSumCodecs']};core={n:v for n,v in owned.items() if v['module'] in core_modules};assert len(core)==63 and sum(v['kind']=='theorem' for v in core.values())==19 and all(v['axioms']==[] for v in core.values())
preserve=read(P/'preservation.json');assert preserve['status']=='passed' and preserve['old_owned_raw_exact']==5926 and preserve['old_local_graph_rows_exact']==12569 and preserve['actual_new_owned_declarations']==193 and preserve['shared_old_declarations']==0
assert preserve['all_prototype_types_universes_kinds_metadata_preserved'] and preserve['all_prototype_axiom_sets_preserved'] and preserve['all_prototype_bodies_preserved_modulo_private_module_prefix_only'];assert preserve['exceptions']==preserve['retired_declarations']==preserve['owner_changes_beyond_module_prefix']==[]
for filename,n,old in [('actual-main155/old-main-comparison.json',5926,True),('old-frozen155-comparison.json',5926,True),('prototype-comparison.json',193,False)]:
 report=read(P/filename);rs=report['rows'];assert len(rs)==n and len({r['name'] for r in rs})==n
 for r in rs:
  assert r['passed'] and r['raw_type_equal'] and r['private_rename_body_equal'] and r['universes_equal'] and r['kind_equal'] and r['metadata_and_recursor_rules_equal'] and r['owner_matches_branch']
  if old:assert r['raw_body_equal'] and r['old_owner']==r['canonical_owner']
old=read(P/'old-owned-preservation.json');assert old['status']=='passed' and old['old_owned_count']==5926 and old['raw_statement_body_universe_kind_metadata_owner_exact'] and old['old_axiom_metadata_exact'] and old['old_local_graph_rows_exact']==12569 and old['fresh_old_axiom_queries']==0 and old['old_main_audit_sha256']==base['main_report_sha256']
by={r['name']:r for r in read(A/'local-references-raw.json')};specs=read(A/'route-specs.json');gates=read(A/'local-all-owned-route-gates.json');fullspecs=read(A/'full-route-specs.json');fullgates=read(A/'all-owned-route-gates.json')
for full,local in [(fullspecs,specs),(fullgates,gates)]:
 assert full.keys()==local.keys()
 for n,s in full.items():
  q=local[n];assert set(q['forbidden'])==set(s['forbidden'])&(by.keys()|{'sorryAx'})
  visible={p for p in s['forbidden_prefixes'] if any(x.startswith(p) for x in by)};assert set(q['forbidden_prefixes'])==visible and set(q['forbidden_prefixes_without_local_vertices'])==set(s['forbidden_prefixes'])-visible
  for k in ['diagnostic_expected_present','diagnostic_kind','fixed_certificate_independence','fixed_suppliers_expected_present','auxiliary_assembly']:assert q[k]==s[k],(n,k)
  assert q['required']==sorted(set(s.get('required',[]))&by.keys()) and q['direct_body']==sorted(set(s.get('direct_body',[]))&by.keys())
  assert q['external_required']==sorted(set(s.get('required',[]))-by.keys()) and q['external_direct_body']==sorted(set(s.get('direct_body',[]))-by.keys())
assert len(specs)==60 and set(gates)==set(owned) and sum(s['diagnostic_only'] for s in specs.values())==33
routes=read(A/'routes.json');assert routes['status']=='passed' and routes['owned_count']==193 and routes['route_count']==60 and routes['diagnostic_owned_count']==38
fixed=read(A/'fixed-supplier-inventory.json');historical=sorted(r['name'] for r in read(A/'historical-supplier-inventory.json'));assert len(fixed)==27 and len(historical)==322 and set(fixed+historical)<=by.keys()
contexts=defaultdict(set)
for s in gates.values():
 if s['diagnostic_expected_present']:contexts[s['diagnostic_kind']].update(s['diagnostic_expected_present'])
contexts={k:sorted(v) for k,v in contexts.items()}
expansion=read(D/'old-prefix-expansion-contract.json');assert expansion['changed_old_report_fields']==0 and expansion['deltas']==[] and expansion['all_other_old_fields_exact_after_global_census_maintenance']
pre=read(D/'canonical-data-preflight.json');assert pre['status']=='passed-canonical166-data-preflight' and pre['old_route_records_preserved']==1032 and pre['old_native_datum_owner_gates_preserved']==327 and pre['old_native_kernel_owner_gates_preserved']==409 and pre['recursive_route_records']==1119 and len(pre['negative_cases'])==19
assert pre['canonical_graph_sha256']==sha(A/'local-references-raw.json') and pre['fresh_owned_axioms_sha256']==sha(A/'owned-axioms.json') and pre['canonical_run_sha256']==sha(A/'Audit-result.json')
c=read(A/'census-final.json');assert c['status']=='passed' and c['audit_result_sha256']==sha(A/'Audit-result.json');census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules'];assert census==pre['native_finite_expansion_audit']['compiled_census']
reviewpath=D/'reviews/template-independent-review.json';review=read(reviewpath);assert review['status'].startswith('passed') and review['unresolved']==[]
for name in ['prepare_checker.py','native-finite-expansion-audit-template.pyfrag','preflight_candidate.py','check_concise.unsealed.py','check_foundation_core.py']:assert review['reviewed_sha256'][name]==sha(D/name)
files=[directory/'manifest.json' for directory in manifests]+[T/'canonical-source-cohort.json',T/'build/inputs.json',T/'build/result.json',D/'baseline/manifest.json',D/'baseline-independent-review.json',D/'canonical-data-preflight.json',D/'old-prefix-expansion-contract.json',reviewpath]
files += [A/f for f in ['Audit-result.json','inputs.json','owned-contract.json','owned-axioms.json','shared-owned-contract.json','shared-owned-axioms.json','local-references-raw.json','full-graph.json','route-specs.json','full-route-specs.json','local-all-owned-route-gates.json','all-owned-route-gates.json','routes.json','census-final.json','fixed-supplier-inventory.json','historical-supplier-inventory.json','summary.json']]
files += [P/f for f in ['preservation.json','old-owned-preservation.json','actual-main155/old-main-comparison.json','old-frozen155-comparison.json','prototype-comparison.json']]
contract={'status':'sealed-canonical-contract','main_applied':False,'baseline_checker_sha256':sha(D/'baseline/check_concise.py'),'baseline_manifest_sha256':sha(B/'manifest.json'),'template_sha256':sha(D/'native-finite-expansion-audit-template.pyfrag'),'inputs_sha256':{os.path.relpath(p,T):sha(p) for p in files},'sources_sha256':sources,'census':census,'route_specs':specs,'new_owned_contract':owned,'shared_owned_contract':{},'all_owned_route_gates':gates,'new_core_owner_contract':core,'fixed_suppliers':fixed,'historical_suppliers':historical,'context_kinds':contexts,'frozen_full_imported_route_evidence':{'path':str((A/'routes.json').relative_to(R)),'sha256':sha(A/'routes.json'),'scope':'193 fresh canonical new-owner builtin/memo queries,60 full imported selected roots and193 supplier gates;33 selected and38 owner contexts explicit. Z10 plus separately labelled W1 external assembly, no joint numeric Specification proof.'},'scope':read(A/'summary.json')['scope'],'raw_preservation':'All5926 old actual-main155 declarations preserve raw expressions/universes/kinds/metadata/owners and12569 old graph rows;193 new prototype declarations preserve statements and bodies modulo private module-prefix relocation only. No shared declarations or expression exceptions.','axiom_scope':'Only193 new declarations queried freshly;5926 old AX sets reused from fresh main155 until full main166 audit.','foundation_checker_sha256':sha(D/'check_foundation_core.py'),'expected_fresh_foundation':{'modules':28,'declarations':1470,'theorems':490},'expected_main_core_public_theorems':557,'old_route_records_preserved':1032,'old_native_datum_owner_gates_preserved':327,'old_native_kernel_owner_gates_preserved':409,'old_prefix_expansion_contract_sha256':sha(D/'old-prefix-expansion-contract.json'),'expanded_old_forbidden_field_updates':0,'selected_record_count_accounting':pre['count_accounting']}
out.write_text(json.dumps(contract,indent=2)+'\n');print(sha(out))
