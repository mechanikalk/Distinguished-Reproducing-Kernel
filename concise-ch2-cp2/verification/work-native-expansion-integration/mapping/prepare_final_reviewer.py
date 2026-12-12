"""Prepare an independent traversal reviewer, unsealed until application/workflow final pins."""
from pathlib import Path
import io,tokenize,re,json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';D=T/'mapping/final-state-review';D.mkdir(exist_ok=True)
p=R/'verification/work-native-kernel-return/mapping/final-state-review-v2/review_final_state.py';text=p.read_text();c=json.loads((T/'canonical-source-cohort.json').read_text())
changes={'155':'166','415':'476','3673':'3772','538':'557','141':'152','126':'141','44':'45','51':'52','12569':'12762','12162':'12569','5926':'6119','5519':'5926','4014':'4121','1407':'1470','471':'490','24':'28','407':'193','409':'193','192':'63','41':'19','32':'33','40':'38','1032':'1119','930':'1032','67':'60','428':'455'}
text=tokenize.untokenize([t._replace(string=changes[t.string]) if t.type==tokenize.NUMBER and t.string in changes else t for t in tokenize.generate_tokens(io.StringIO(text).readline)])
text=text.replace('work-native-kernel-return','work-native-expansion-integration').replace('native-kernel-return-baseline','native-finite-expansion-baseline').replace('native-kernel-return-canonical-checkpoint','native-finite-expansion-canonical-checkpoint').replace('native-kernel-return-preservation-checkpoint','native-finite-expansion-preservation-checkpoint').replace('integration-native-kernel-return','integration-native-finite-expansion')
text=text.replace('final155','final166').replace('pre_native_kernel_return_manifest','pre_native_finite_expansion_manifest').replace('native_kernel_return_checkpoint','native_finite_expansion_checkpoint')
text=re.sub(r'^REVIEW_INPUTS_SHA=.*$','REVIEW_INPUTS_SHA=None',text,flags=re.M)
text=re.sub(r'^NAMES=.*$','NAMES='+repr([n.removeprefix('Concise.') for n in c['new_modules']]),text,flags=re.M)
text=re.sub(r'^CORE_MODULES=.*$',"CORE_MODULES={'Concise.NativeAdjointKernelCore','Concise.NativeFiniteSumCore','Concise.NativeExpansionCore','Concise.NativeFiniteSumCodecs'}",text,flags=re.M)
text=text.replace("'e9b2c05580ca716eae664c28e3cb187a10019b2634c39fdc3eee68ec28a956ff'","'ae24961bb52ebaca7fcc27a39171d0dc7e10e91f16e17c55f35e6df988a158fc'")
text=text.replace("len(application['changes'])==35","len(application['changes'])==27").replace('(166,15,0,0,152)','(166,11,0,0,152)')
a=text.index('counts={');b=text.index('\nfor k,n in counts',a)
text=text[:a]+"counts={'source_files':166,'public_theorems':3772,'owned_declarations':6119,'owned_theorems':4121,'new_native_owned_declarations':193,'core_theorems':557,'foundation_declarations':1470,'foundation_theorems':490,'foundation_modules':28,'certificate_routes':122,'construction_routes':455,'native_finite_expansion_routes':27,'native_finite_expansion_diagnostics':33,'native_finite_expansion_all_owned_routes':193,'native_finite_expansion_shared_owned_routes':0,'selected_route_records':1119,'native_finite_expansion_all_owned_contexts':38}"+text[b:]
text=text.replace("rec['new_internal_kernel_return_problem_schemas']==2", "rec['new_internal_finite_expansion_problem_schemas']==1 and rec['preserved_internal_kernel_return_problem_schemas']==2 and rec['external_full_specification_assembly'] is True and rec['joint_encoded_specification_member'] is False")
text=text.replace('# Fresh standalone foundation report covers old18 plus exact6 new core modules.','# Fresh standalone foundation report covers old24 plus exact4 new core modules.')
a=text.index("focused=read(canonical/'owned-axioms.json')");b=text.index("specs=read(canonical/'route-specs.json')",a)
text=text[:a]+'''focused=read(canonical/'owned-axioms.json')['rows'];shared=read(canonical/'shared-owned-axioms.json')['rows']
assert len(focused)==193 and {r['name'] for r in focused}==set(newowned) and shared==[]
for item in focused:
 row=rows[item['name']];assert row['module']==item['module'] and row['kind']==item['kind']
 assert sorted(row['axioms'])==sorted(item['builtin_axioms'])==sorted(item['memoized_axioms'])
'''+text[b:]
text=text.replace('set(newowned)|shared_names','set(newowned)')
text=text.replace("native=report['native_kernel_return_audit']", "native=report['native_finite_expansion_audit']")
text=text.replace("native['route_count']==len(native['routes'])==35", "native['route_count']==len(native['routes'])==27")
text=text.replace("rec['native_kernel_return_context_diagnostics']", "rec['native_finite_expansion_context_diagnostics']")
text=text.replace("native['shared_owned_gate_count']==2", "native['shared_owned_gate_count']==0 and native['shared_owned_contract']=={}")
a=text.index('# Replay exactly the257');b=text.index('def route_map(',a)
text=text[:a]+"# Preserve every old155 selected record and both separate owner-policy populations literally.\noldreport=read(B/'verification/concise-audit.json')\n"+text[b:]
a=text.index('oldroutes=route_map(');b=text.index('# Preserve all old owners',a)
text=text[:a]+'''oldroutes=route_map(oldreport);newroutes=route_map(report)
assert len(oldroutes)==1032 and len(newroutes)==1119 and not oldroutes.keys()-newroutes.keys()
for path,value in oldroutes.items():assert newroutes[path]==value,path
for key,size in [('native_datum_audit',327),('native_kernel_return_audit',409)]:
 assert len(oldreport[key]['all_owned_routes'])==size and oldreport[key]['all_owned_routes']==report[key]['all_owned_routes']
assert report['native_kernel_return_audit']['shared_owned_contract']==oldreport['native_kernel_return_audit']['shared_owned_contract'] and report['native_kernel_return_audit']['shared_owned_gate_count']==2
assert rec['old_selected_route_records_preserved_in_baseline']==rec['old_selected_route_records_exact']==fresh['old_selected_route_records_preserved_exactly']==1032
assert rec['preserved_old_native_datum_owner_gates']==327 and rec['preserved_old_native_kernel_return_owner_gates']==409 and rec['preserved_old_shared_owner_gates']==2
assert fresh['old_separate_owner_gates_preserved']=={'native_datum':327,'native_kernel_return':409,'shared_with_old':2}
'''+text[b:]
text=text.replace('# Preserve all old owners exactly; classify the two prototype duplicates without inventing new owners.','# Preserve all old owners exactly; all193 prototype owners are genuinely new here.')
text=text.replace("preserve/'old-main-comparison.json'", "preserve/'actual-main155/old-main-comparison.json'")
a=text.index("aggregate=read(preserve/'preservation.json')");b=text.index('# The root\'s pinned fail-stop runner',a)
text=text[:a]+'''aggregate=read(preserve/'preservation.json');assert aggregate['status']=='passed'
assert aggregate['actual_new_owned_declarations']==193 and aggregate['shared_old_declarations']==0 and aggregate['prototype_variant_rows']==193
assert aggregate['exceptions']==aggregate['retired_declarations']==aggregate['owner_changes_beyond_module_prefix']==[]
assert aggregate['old_owned_raw_exact']==5926 and aggregate['old_local_graph_rows_exact']==12569
assert aggregate['all_prototype_types_universes_kinds_metadata_preserved'] and aggregate['all_prototype_axiom_sets_preserved'] and aggregate['all_prototype_bodies_preserved_modulo_private_module_prefix_only']
proto=read(preserve/'prototype-comparison.json');assert proto['status']=='passed' and len(proto['rows'])==193
assert {r['name'] for r in proto['rows']}==set(newowned)
for r in proto['rows']:
 assert all(r[k] for k in ['raw_type_equal','private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'])
 assert r['canonical_owner']==rows[r['name']]['module']
assert sum(r['raw_body_equal'] for r in proto['rows'])==189
'''+text[b:]
text=text.replace("and '155' in (R/rel).read_text()", "and '166' in (R/rel).read_text()")
a=text.index(" 'scope':'Independent read-only final166 review:");b=text.index(" 'main_report_sha256':",a)
text=text[:a]+" 'scope':'Independent read-only final166 review: source/owner/AX census, fresh foundation, original snapshots,44 preserved top histories141 old stages,695 ledger semantics,193 new owners, all1119 selected records and all1032+327+409 old policies checked without importing workflow/checker functions. External assembly remains distinct from a joint encoded Specification member.',\n"+text[b:]
text=text.replace("'shared_existing_old_owners':2", "'shared_existing_old_owners':0")
text=text.replace("'old_additive_exclusion_fields':257", "'old_additive_exclusion_fields':0,'old_separate_native_kernel_return_owner_gates':409,'old_shared_owner_gates':2")
text=text.replace(",delta_path,Q/'finalization-run/result.json'", ",Q/'finalization-run/result.json'")
text=text.replace("assert native['shared_owned_gate_count']==0 and native['shared_owned_contract']=={}", "assert native['shared_owned_gate_count']==0 and native['shared_owned_contract']=={}\nassert native['auxiliary_assembly_selected_route_count']==7 and native['auxiliary_assembly_owner_count']==8")
text=text.replace("assert len(reached)==actual['local_dependency_count'] and actual['module']==rows[root]['module'] and actual['kind']==rows[root]['kind']", "assert len(reached)==actual['local_dependency_count'] and actual['module']==rows[root]['module'] and actual['kind']==rows[root]['kind']\n assert actual['auxiliary_assembly']==g['auxiliary_assembly']==(rows[root]['module']=='Concise.NativeSpecificationAssembly')")
text=text.replace("actual=(native['diagnostics'] if spec['diagnostic_only'] else native['routes'])[root]", "actual=(native['diagnostics'] if spec['diagnostic_only'] else native['routes'])[root]\n assert actual['auxiliary_assembly']==spec['auxiliary_assembly']==(rows[root]['module']=='Concise.NativeSpecificationAssembly')")
# No literal historical dates, snapshot hashes, or original metadata paths are rewritten.
assert '2026-10-27-selection-explained' in text and '2026-15-27' not in text
compile(text,str(D/'review_final_state.py'),'exec');(D/'review_final_state.py').write_text(text)
print(hashlib.sha256(text.encode()).hexdigest())
