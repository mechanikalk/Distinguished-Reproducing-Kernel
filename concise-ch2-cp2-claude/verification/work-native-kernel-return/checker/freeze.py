"""Freeze independently reviewed155 private checker files; no main application."""
from pathlib import Path
import argparse,hashlib,json,shutil
D=Path(__file__).resolve().parent;Y=D.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--review',type=Path,required=True);p.add_argument('--review-sha256',required=True);a=p.parse_args()
assert not (D/'manifest.json').exists(),'Never overwrite a frozen package'
assert sha(a.review)==a.review_sha256;review=read(a.review)
assert review['status']=='passed' and review['unresolved']==[] and review['ready_for_main_application'] is True
assert review['reviewed_checker_sha256']==sha(D/'check_concise.py')
contract=read(D/'native-kernel-return-final-contract.json');pre=read(D/'final-preflight.json')
assert contract['status']=='sealed-canonical-contract'
for rel,h in contract['inputs_sha256'].items():assert sha(Y/rel)==h,rel
assert contract['foundation_checker_sha256']==sha(D/'check_foundation_core.py')
assert pre['status']=='passed-sealed155-checker-preflight' and pre['checker_sha256']==sha(D/'check_concise.py')
assert pre['contract_sha256']==sha(D/'native-kernel-return-final-contract.json') and pre['old_route_records_preserved']==930
assert pre['old_native_datum_owner_gates_preserved']==327 and pre['expanded_old_forbidden_field_updates']==257
assert pre['old_prefix_expansion_contract_sha256']==sha(D/'old-prefix-expansion-contract.json')
assert len(pre['negative_cases'])==15 and all(c['rejected'] for c in pre['negative_cases'])
assert pre['actual_fresh_new_axiom_rows']==407 and pre['fresh_shared_old_axiom_rows']==2
reviews=D/'reviews';reviews.mkdir(exist_ok=True);shutil.copyfile(a.review,reviews/'final-checker-independent-review.json')
shutil.copyfile(Y/'mapping/checker-review/template-independent-review.json',reviews/'initial-template-independent-review.json')
fixed_report=read(D/'fixed-supplier-report-replay.json');assert fixed_report['status']=='passed-exact-fixed-supplier-report-replay' and fixed_report['preflight_sha256']==sha(D/'final-preflight.json')
count=read(D/'count-accounting.json');assert count['resulting_selected_report_records']==pre['recursive_route_records']==1032
status={'status':'passed-reviewed-sealed155-private-checker','main_applied':False,'main_checker_sha256':sha(D/'check_concise.py'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),
 'contract_sha256':sha(D/'native-kernel-return-final-contract.json'),'preflight_sha256':sha(D/'final-preflight.json'),'independent_review_sha256':a.review_sha256,
 'source_count':155,'new_owners':407,'shared_existing_old_owners':2,'new_core_owners_empty_axioms':192,'old_routes_preserved':930,'old_native_datum_owner_gates_preserved':327,
 'native_ordinary_routes':35,'native_diagnostics':32,'all_owned_direction_gates':409,'context_bearing_owner_gates':40,'recursive_selected_route_records':1032,'geometry_routes':428,
 'fixed_supplier_report_replay_sha256':sha(D/'fixed-supplier-report-replay.json'),'old_expanded_exclusion_fields':257,'old_prefix_expansion_contract_sha256':sha(D/'old-prefix-expansion-contract.json'),'selected_record_accounting':count,
 'expected_main_core_public_theorems':538,'expected_fresh_foundation':{'modules':24,'declarations':1407,'theorems':471},
 'scope':'Bounded155 main checker and24-module standalone checker. Old5519 raw proofs/owners remain exact. Frozen930 selected records and327 separate old owner gates remain unchanged as baseline evidence; current report strengthens exactly257 absent-name lists through unchanged prefix predicates. New407 and2 shared old owners have fresh focused AX,67 distinct selected roots yield102 new report records, and409 owner direction gates remain explicit. Main/foundation audits are still required; no foundation elimination or full Specification closure claim.'}
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n')
files={str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p.name!='manifest.json'}
manifest={**status,'status':'passed-private-native-kernel-return-checker-package','files':files,'file_count':len(files)}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(sha(D/'manifest.json'))
