from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Y/'mapping';K=R/'verification/native-kernel-return-checker-checkpoint';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rec=lambda p:{'path':str(p.relative_to(R)),'sha256':sha(p)}
assert not (D/'integration-native-kernel-return-ready.json').exists()
top=read(D/'integration-native-kernel-return-canonical-fixed.json');review=read(D/'checker-review/final-independent-review.json');assert review['status']=='passed' and review['unresolved']==[] and review['ready_for_main_application']
assert review['reviewed_checker_sha256']==sha(Y/'checker/check_concise.py') and review['reviewed_foundation_checker_sha256']==sha(Y/'checker/check_foundation_core.py')
for package in [K/'manifest.json',R/top['canonical_package']['path'],R/top['preservation_package']['path'],R/top['prototype_packages'][0]['path']]:
 m=read(package)
 for rel,h in m['files'].items():assert sha(package.parent/rel)==h,rel
assert sha(K/'check_concise.py')==review['reviewed_checker_sha256'] and sha(K/'check_foundation_core.py')==review['reviewed_foundation_checker_sha256']
contract=read(K/'native-kernel-return-final-contract.json');pre=read(K/'final-preflight.json');assert pre['status']=='passed-sealed155-checker-preflight' and pre['checker_sha256']==review['reviewed_checker_sha256'] and pre['contract_sha256']==sha(K/'native-kernel-return-final-contract.json')
assert {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}==read(B/'manifest.json')['source_sha256']
top.update(ready=True,pending=[],status='canonical-proof-and-checker-ready-awaiting-main-application',checker_package=rec(K/'manifest.json'),checker_review=rec(D/'checker-review/final-independent-review.json'),checker_contract=rec(K/'native-kernel-return-final-contract.json'))
top['counts'].update(selected_route_records=pre['recursive_route_records'],distinct_new_selected_roots=67,new_ordinary_roots=35,new_diagnostic_roots=32,separate_per_owner_policy_gates=409,shared_old_owner_policy_gates=2,expected_main_core_public_theorems=pre['expected_main_core_public_theorems'],expected_fresh_foundation=pre['expected_fresh_foundation'])
top['fixed_supplier_report_scope']='Selected-route fixed_suppliers_reached records actual intersections with all17 fixed suppliers, independently equal to full imported evidence. fixed_suppliers_monitored_expected separately records exceptions to monitored exclusions. Arbitrary-code independence gates retain all fixed exclusions; dedicated construction endpoints can use their explicitly permitted certificates.'
top['execution_boundary']='Ready for the separately reviewed35-write application to the separate concise copy. Complete fresh main and isolated foundation audits remain required before metadata finalization. No main execution is claimed by this manifest.'
p=D/'integration-native-kernel-return-ready.json';p.write_text(json.dumps(top,indent=2)+'\n');print(sha(p))
