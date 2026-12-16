from pathlib import Path
import re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path(__file__).resolve().parent
s=(R/'verification/work-native-geometry/independent-final-state/review_final_state.py').read_text()
s=s.replace('final130','final140').replace("Q=R/'verification/work-native-geometry'","Q=R/'verification/work-native-datum-clauses'").replace("B=R/'verification/native-geometry-baseline'","B=R/'verification/native-datum-clauses-baseline'")
s=re.sub(r"REVIEW_INPUTS_SHA='[0-9a-f]+'",'REVIEW_INPUTS_SHA=None',s)
s=re.sub(r'NAMES=\[.*?\]',"NAMES=['NativeIdealCore','NativeIdealSemantics','NativeUniquePairCore','NativeUniquePairSemantics','NativeUniquePairCodecs','NativeCompanionCore','NativeCompanionMeaning','NativeUniquePairInterpretation','NativeUniquePairMembership','NativeCompanionMembership']",s,count=1)
s=re.sub(r'CORE_MODULES=\{.*?\}',"CORE_MODULES={'Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore'}",s,count=1)
s=re.sub(r'EXCEPTIONS=\{.*?\}\nDIAGNOSTICS=\{.*?\}\nCONTEXT=.*?\n',"EXCEPTIONS=set()\ncanonical=R/'verification/native-datum-clauses-canonical-checkpoint'\npreserve=R/'verification/native-datum-clauses-preservation-checkpoint'\nDIAGNOSTICS={n for n,r in read(canonical/'route-specs.json').items() if r['diagnostic_only']}\nEXPECTED_CONTEXT={n:set(r['diagnostic_expected_present']) for n,r in read(canonical/'local-all-owned-route-gates.json').items()}\n",s,count=1)
s=s.replace('fa5b999bbed09ff81bc3f214a850a5b2581cfd8e8a7ac3440434abcc1a74f0f2','c0663b9d85185e63e8e54b6370d0847686ce908c0e2c88eae758a60a45f353ba').replace("len(baseline['files'])==355","len(baseline['files'])==403")
s=s.replace('len(current)==130','len(current)==140').replace('==3335','==3480').replace('==454','==497')
s=s.replace('integration-native-geometry','integration-native-datum-clauses').replace('pre_native_geometry_manifest','pre_native_datum_clauses_manifest').replace('native_geometry_checkpoint','native_datum_clauses_checkpoint')
s=s.replace("len(application['changes'])==27","len(application['changes'])==25").replace('==(130,11,0,0,116)','==(140,10,0,0,126)')
s=re.sub(r"counts=\{.*?\}\n", "counts={'source_files':140,'public_theorems':3480,'owned_declarations':5519,'owned_theorems':3790,'new_native_owned_declarations':327,'core_theorems':497,'foundation_declarations':1215,'foundation_theorems':430,'foundation_modules':18,'certificate_routes':122,'construction_routes':393,'native_unique_pair_routes':47,'native_unique_pair_diagnostics':17,'native_unique_pair_all_owned_routes':327,'native_unique_pair_all_owned_contexts':19}\n",s,count=1)
s=s.replace("rec['preserved_old_owned_declarations']==4339","rec['preserved_old_owned_declarations']==5192").replace('==(116,116,0,42,35,136,3)','==(126,126,0,43,35,136,3)').replace("fresh['exact_replayed_metadata_files']==49","fresh['exact_replayed_metadata_files']==50")
s=s.replace('len(actual_tops)==42','len(actual_tops)==43').replace('len(newby)==len(stages)==116 and len(oldby)==105','len(newby)==len(stages)==126 and len(oldby)==116')
s=s.replace('len(rows)==len(rawrows)==11835','len(rows)==len(rawrows)==12162').replace('len(owned)==5192','len(owned)==5519').replace("==3629","==3790").replace('len(newowned)==853','len(newowned)==327').replace('len(native_core)==492','len(native_core)==174').replace('==201','==43')
s=s.replace('# Fresh standalone foundation report covers old11 plus exact3 native core modules.','# Fresh standalone foundation report covers old14 plus exact4 new core modules.')
s=s.replace('len(fm)==14','len(fm)==18').replace('==1041','==1215').replace('==387','==430')
s=s.replace("canonical=Q/'canonical-audit';preserve=Q/'canonical-preservation'",'# Canonical and preservation package paths were pinned above.')
s=s.replace('5a87543922fc4cf87f823f2ce7660b05cb30a25f1b39c282c6a643c6efd12fba','9f3a65823775f8824cbf6a5c02ff57415a557352b07483d71a5b473eb2da960e').replace('b24b9ccddd80685008b6aa265b02527c5eae5bce6249f7f0f849a23d390fd8ae','cd39d486a9f75df941879041e9cfc31de1852f5f572c6d4c8dc350e9d80f8b34')
s=s.replace('len(local)==11835','len(local)==12162').replace('len(focused)==853','len(focused)==327').replace('len(specs)==53','len(specs)==64')
s=s.replace("assert hits==({CONTEXT} if root in DIAGNOSTICS else set())==set(spec['diagnostic_expected_present'])","assert hits==EXPECTED_CONTEXT[root]==set(spec['diagnostic_expected_present'])")
s=s.replace("   if 'diagnostic_suppliers_reached' in value:assert set(value['diagnostic_suppliers_reached'])=={CONTEXT}<=reached","   if 'diagnostic_suppliers_reached' in value and root in EXPECTED_CONTEXT:assert set(value['diagnostic_suppliers_reached'])==EXPECTED_CONTEXT[root]<=reached")
s=s.replace('len(route_records)==819','len(route_records)==930')
a=s.index("native=report['native_geometry_audit']");b=s.index('# Exact preservation of every old owner',a)
s=s[:a]+'''native=report['native_datum_audit'];assert native['owned_declaration_count']==327 and native['route_count']==len(native['routes'])==47
assert native['diagnostic_route_count']==len(native['diagnostics'])==17 and set(native['diagnostics'])==DIAGNOSTICS
assert rec['native_unique_pair_context_diagnostics']==native['diagnostics']
allg=read(canonical/'local-all-owned-route-gates.json');assert set(allg)==set(newowned)
assert native['all_owned_route_count']==len(native['all_owned_routes'])==327
assert set(native['all_owned_routes'])==set(newowned)
for root,g in allg.items():
 reached=closure(root);actual=native['all_owned_routes'][root]
 assert set(g['forbidden'])&reached==EXPECTED_CONTEXT[root]
 assert not any(any(n.startswith(p) for p in g['forbidden_prefixes']) for n in reached)
 assert set(actual['diagnostic_suppliers_reached'])==EXPECTED_CONTEXT[root]
 assert len(reached)==actual['local_dependency_count'] and not set(actual['forbidden_absent'])&reached
assert sum(bool(r['diagnostic_suppliers_reached']) for r in native['all_owned_routes'].values())==19
# Every prior route record must retain its exact assertions and dependency count.
def route_map(value,path=(),out=None):
 if out is None:out={}
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=value.keys():out[path]=value
  for k,v in value.items():route_map(v,path+(k,),out)
 elif isinstance(value,list):
  for i,v in enumerate(value):route_map(v,path+(i,),out)
 return out
old_route_map=route_map(read(B/'verification/concise-audit.json'));new_route_map=route_map(report)
assert len(old_route_map)==819 and len(new_route_map)==930
for path,value in old_route_map.items():assert new_route_map[path]==value,path
''' + s[b:]
s=s.replace('len(oldrows)==10982','len(oldrows)==11835').replace("==4339","==5192")
a=s.index("aggregate=read(preserve/'preservation.json')");b=s.index("for rel,h in rec['documentation_sha256']",a)
s=s[:a]+'''aggregate=read(preserve/'preservation.json');assert aggregate['status']=='passed-exact-prototype-to-canonical-preservation'
assert aggregate['new_unique_owners']==327 and aggregate['prototype_variant_rows']==len(aggregate['rows'])==327
assert aggregate['new_unique_exact_bodies_mod_private_prefix']==327 and aggregate['new_generated_body_exception_names']==[]
assert aggregate['new_generated_body_exception_variant_rows']==0 and aggregate['duplicate_public_generated_names']==0
assert aggregate['new_unique_raw_bodies_equal_in_all_variants']==321
for r in aggregate['rows']:
 assert r['raw_type_equal'] and r['private_rename_type_equal'] and r['private_rename_body_equal']
 assert r['universes_equal'] and r['kind_equal'] and r['metadata_and_recursor_rules_equal'] and r['owner_matches_branch'] and r['axioms_equal'] and r['passed']
 assert r['canonical_axioms']==sorted(rows[r['name']]['axioms'])
''' + s[b:]
s=s.replace("assert '130' in text","assert '140' in text")
s=s.replace("'stages':116,'links':42","'stages':126,'links':43").replace("'old_owned_raw_exact':4339,'old_local_rows_exact':10982","'old_owned_raw_exact':5192,'old_local_rows_exact':11835").replace("'prototype_variant_rows':868,'new_exact_mod_private_prefix':851","'prototype_variant_rows':327,'new_exact_mod_private_prefix':327")
s=s.replace("'canonical_native_routes_rechecked':53,'all_current_route_records_rechecked':819,'native_original_kernel_context_diagnostics':sorted(DIAGNOSTICS)","'canonical_native_routes_rechecked':64,'all_new_owned_direction_gates_rechecked':327,'all_current_route_records_rechecked':930,'native_companion_context_diagnostics':sorted(DIAGNOSTICS)")
(D/'review_final_state.py').write_text(s)
print('prepared unsealed final140 reviewer')
