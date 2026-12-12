"""Freeze the reviewed private140 checker package; writes only its own directory."""
from pathlib import Path
import argparse,hashlib,json,shutil
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--review',required=True);p.add_argument('--review-sha256',required=True);a=p.parse_args()
assert not (D/'manifest.json').exists(),'Do not overwrite a frozen package'
review_path=Path(a.review);assert sha(review_path)==a.review_sha256
review=read(review_path)
assert review['status']=='passed' and review['unresolved']==[] and review['ready_for_main_application'] is True
assert review['reviewed_checker_sha256']==sha(D/'check_concise.py')
# The explicit foundation field is checked by the reviewer; independently bind our contract as well.
contract=read(D/'native-datum-final-contract.json');pre=read(D/'final-preflight.json')
assert contract['status']=='sealed-canonical-contract'
for rel,h in contract['inputs_sha256'].items():assert sha(N/rel)==h,rel
assert contract['foundation_checker_sha256']==sha(D/'check_foundation_core.py')
assert pre['status']=='passed-private-sealed140-checker-preflight' and pre['checker_sha256']==sha(D/'check_concise.py')
assert pre['contract_sha256']==sha(D/'native-datum-final-contract.json') and pre['old_route_records_preserved']==819
assert len(pre['negative_cases'])==12 and all(c['rejected'] for c in pre['negative_cases'])
reviews=D/'reviews';reviews.mkdir(exist_ok=True)
shutil.copyfile(review_path,reviews/'final-checker-independent-review.json')
for name in ['template-independent-review.json','template-guard-supplement.json']:
 shutil.copyfile(N/'mapping/checker-review'/name,reviews/name)
files={str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p.name!='manifest.json'}
out={'status':'passed-private-native-datum-clauses-checker-package','main_applied':False,
 'main_checker_sha256':sha(D/'check_concise.py'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),
 'contract_sha256':sha(D/'native-datum-final-contract.json'),'preflight_sha256':sha(D/'final-preflight.json'),
 'independent_review_sha256':a.review_sha256,'source_count':140,'new_owners':327,'new_core_owners_empty_axioms':174,
 'old_routes_preserved':819,'native_ordinary_routes':47,'native_diagnostics':17,'all_owned_direction_gates':327,
 'recursive_selected_route_records':930,'geometry_routes':393,'files':files,'file_count':len(files),
 'scope':'Bounded140 main checker and standalone18-module checker, privately prepared and independently reviewed. All5192 old raw declarations and819 route records preserved. Fresh327 owned builtin/memo AX and full imported directions support the new contracts. Exact numeric-index and original datum existence/history diagnostics remain explicit. Complete main and standalone foundation audits remain required after application; no full Specification or foundation elimination claim.'}
(D/'manifest.json').write_text(json.dumps(out,indent=2)+'\n');print(sha(D/'manifest.json'))
