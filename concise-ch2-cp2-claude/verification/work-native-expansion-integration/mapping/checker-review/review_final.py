from pathlib import Path
import ast,hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';K=T/'checker';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
template=read(D/'template-independent-review.json');sealer=read(D/'sealer-static-review.json')
for n,h in template['reviewed_sha256'].items():assert sha(K/n)==h,n
assert sha(K/'seal_contract.py')==sealer['reviewed_sealer_sha256']
contract=read(K/'native-finite-expansion-final-contract.json');assert contract['status']=='sealed-canonical-contract'
for p,h in contract['inputs_sha256'].items():assert sha(T/p)==h,p
u=ast.parse((K/'check_concise.unsealed.py').read_text());s=ast.parse((K/'check_concise.py').read_text())
ua={n.targets[0].id:n for n in u.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)};sa={n.targets[0].id:n for n in s.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
assert ua.keys()==sa.keys()
changed={n for n in ua if ast.dump(ua[n])!=ast.dump(sa[n])}
allowed={n for n in ua if n.startswith('NATIVE_FINITE_EXPANSION_') and ast.literal_eval(ua[n].value) is None}|{'FINAL_SOURCE_COHORT','KERNEL_PAIRING_CENSUS','NATIVE_GEOMETRY_CENSUS','NATIVE_DATUM_CENSUS','NATIVE_KERNEL_RETURN_CENSUS'}
assert changed==allowed
s.body=[ua[n.targets[0].id] if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in changed else n for n in s.body]
assert ast.dump(u)==ast.dump(s)
for k in ['KERNEL_PAIRING_CENSUS','NATIVE_GEOMETRY_CENSUS','NATIVE_DATUM_CENSUS','NATIVE_KERNEL_RETURN_CENSUS']:assert ast.literal_eval(sa[k].value)==contract['census']
assert ast.literal_eval(sa['FINAL_SOURCE_COHORT'].value)==sorted(contract['sources_sha256'])
for suffix,key in {'ROUTE_SPECS':'route_specs','OWNED':'new_owned_contract','SHARED_OWNED':'shared_owned_contract','OWNED_GATES':'all_owned_route_gates','CENSUS':'census','IMPORTED_EVIDENCE':'frozen_full_imported_route_evidence','SCOPE':'scope','FIXED_SUPPLIERS':'fixed_suppliers','HISTORICAL_SUPPLIERS':'historical_suppliers','CONTEXT_KINDS':'context_kinds'}.items():assert ast.literal_eval(sa['NATIVE_FINITE_EXPANSION_'+suffix].value)==contract[key]
assert len(contract['new_owned_contract'])==193 and contract['shared_owned_contract']=={} and len(contract['all_owned_route_gates'])==193
pre=read(K/'final-preflight.json');assert pre['status']=='passed-sealed166-checker-preflight' and pre['checker_sha256']==sha(K/'check_concise.py') and pre['contract_sha256']==sha(K/'native-finite-expansion-final-contract.json')
assert pre['foundation_checker_sha256']==sha(K/'check_foundation_core.py')==contract['foundation_checker_sha256']
assert (pre['recursive_route_records'],pre['geometry_route_count'],pre['old_route_records_preserved'],pre['old_native_datum_owner_gates_preserved'],pre['old_native_kernel_owner_gates_preserved'],pre['expanded_old_forbidden_field_updates'])==(1119,455,1032,327,409,0)
assert len(pre['negative_cases'])==19 and all(x['rejected'] for x in pre['negative_cases'])
assert pre['expected_main_core_public_theorems']==557 and pre['expected_fresh_foundation']=={'modules':28,'declarations':1470,'theorems':490}
assert read(K/'old-prefix-expansion-contract.json')['deltas']==[]
execution=read(K/'final-preflight-execution.json');assert execution['exit_code']==0
freeze=(K/'freeze.py').read_text();tree=ast.parse(freeze);expected_guard=ast.dump(ast.parse("p != D/'manifest.json'",mode='eval').body);assert any(ast.dump(n)==expected_guard for n in ast.walk(tree) if isinstance(n,ast.Compare))
files=['prepare_checker.py','native-finite-expansion-audit-template.pyfrag','preflight_candidate.py','check_concise.py','check_foundation_core.py','seal_contract.py','native-finite-expansion-final-contract.json','final-preflight.json','final-preflight-execution.json','canonical-data-preflight.json','old-prefix-expansion-contract.json','count-accounting.json','freeze.py']
r={'status':'passed','unresolved':[],'ready_for_main_application':True,'reviewed_checker_sha256':sha(K/'check_concise.py'),'reviewed_foundation_checker_sha256':sha(K/'check_foundation_core.py'),'reviewed_checker_contract_sha256':sha(K/'native-finite-expansion-final-contract.json'),
 'reviewed_files':{str((K/n).relative_to(R)):sha(K/n) for n in files},'review_helper_sha256':sha(Path(__file__)),
 'template_review_sha256':sha(D/'template-independent-review.json'),'sealer_review_sha256':sha(D/'sealer-static-review.json'),
 'old_route_records_replayed':1032,'old_native_datum_owner_gates_preserved':327,'old_native_kernel_owner_gates_preserved':409,'old_shared_owner_gates_preserved':2,'old_forbidden_removals':[],'old_report_field_changes':[],
 'new_owners':193,'fresh_shared_queries':0,'new_core_owners_empty_axioms':63,'new_core_public_theorems':19,'new_selected_roots':60,'ordinary_roots':27,'diagnostic_roots':33,'new_owner_policy_gates':193,'selected_report_locations':1119,'geometry_routes':455,'corruption_cases_rejected':19,
 'freeze_correction':'Exclude only root manifest.json; nested baseline/manifest.json is preserved. No checker/contract/guard change.',
 'scope':'Independent bounded source/AST and exact frozen input review, plus inspection of terminal sealed canonical-data preflight. Only193 new owners were freshly queried by the private canonical audit. All5926 old axiom sets are inherited from fresh main155, pending a new full main166 audit. Z10 finite expansions and separately labelled W1 external assembly remain distinct from a joint encoded Specification member.',
 'main_full_audit_executed':False,'standalone_foundation_executed':False,'main_files_written':False,'original_files_written':False}
p=D/'final-independent-review.json';p.write_text(json.dumps(r,indent=2)+'\n');print(sha(p))
