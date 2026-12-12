"""Freeze reviewed166 private checkers; main application remains a separate action."""
from pathlib import Path
import argparse,hashlib,json,shutil
D=Path(__file__).resolve().parent;T=D.parent;R=T.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--review',type=Path,required=True);p.add_argument('--review-sha256',required=True);a=p.parse_args()
assert not (D/'manifest.json').exists() and sha(a.review)==a.review_sha256
v=read(a.review);assert v['status']=='passed' and v['unresolved']==[] and v['ready_for_main_application'] is True
assert v['reviewed_checker_sha256']==sha(D/'check_concise.py') and v['reviewed_foundation_checker_sha256']==sha(D/'check_foundation_core.py')
for rel,h in v['reviewed_files'].items():assert sha(R/rel)==h,rel
c=read(D/'native-finite-expansion-final-contract.json');assert c['status']=='sealed-canonical-contract'
for rel,h in c['inputs_sha256'].items():assert sha(T/rel)==h,rel
q=read(D/'final-preflight.json');assert q['status']=='passed-sealed166-checker-preflight' and q['checker_sha256']==sha(D/'check_concise.py') and q['contract_sha256']==sha(D/'native-finite-expansion-final-contract.json')
assert (q['old_route_records_preserved'],q['old_native_datum_owner_gates_preserved'],q['old_native_kernel_owner_gates_preserved'],q['expanded_old_forbidden_field_updates'])==(1032,327,409,0)
assert q['actual_fresh_new_axiom_rows']==193 and q['fresh_shared_old_axiom_rows']==0 and len(q['negative_cases'])==19 and all(x['rejected'] for x in q['negative_cases'])
count=read(D/'count-accounting.json');assert count['selected_report_locations']==q['recursive_route_records']==1119 and q['geometry_route_count']==455
shutil.copyfile(a.review,D/'reviews/final-checker-independent-review.json')
status={'status':'passed-reviewed-sealed166-private-checker','main_applied':False,'main_checker_sha256':sha(D/'check_concise.py'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),'contract_sha256':sha(D/'native-finite-expansion-final-contract.json'),'preflight_sha256':sha(D/'final-preflight.json'),'independent_review_sha256':a.review_sha256,'source_count':166,'new_owners':193,'shared_existing_old_owners':0,'new_core_owners_empty_axioms':63,'old_routes_preserved':1032,'old_native_datum_owner_gates_preserved':327,'old_native_kernel_owner_gates_preserved':409,'native_ordinary_routes':27,'native_diagnostics':33,'all_owned_direction_gates':193,'context_bearing_owner_gates':38,'recursive_selected_route_records':1119,'geometry_routes':455,'old_expanded_exclusion_fields':0,'old_prefix_expansion_contract_sha256':sha(D/'old-prefix-expansion-contract.json'),'selected_record_accounting':count,'expected_main_core_public_theorems':557,'expected_fresh_foundation':{'modules':28,'declarations':1470,'theorems':490},'scope':'Bounded166 main checker and28-module standalone checker. Old5926 raw proofs/owners and all1032 selected plus327+409 owner report records remain exact; zero old prefix/report changes. New193 declarations have fresh focused AX,60 distinct selected roots appear in87 new report locations, and193 owner direction gates are separate. Z10 finite expansions plus separately labelled W1 external assembly; no joint numeric Specification proof/member or foundational closure claim. Full main/foundation runs remain required.'}
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n');files={str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p!=D/'manifest.json'};manifest={**status,'status':'passed-private-native-finite-expansion-checker-package','files':files,'file_count':len(files)};(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(sha(D/'manifest.json'))
