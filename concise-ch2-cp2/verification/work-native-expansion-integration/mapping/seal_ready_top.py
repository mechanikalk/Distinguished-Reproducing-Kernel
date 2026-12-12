from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';D=T/'mapping';K=R/'verification/native-finite-expansion-checker-checkpoint';B=R/'verification/native-finite-expansion-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rec=lambda p:{'path':str(p.relative_to(R)),'sha256':sha(p)}
out=D/'integration-native-finite-expansion-ready.json';assert not out.exists()
top=read(D/'integration-native-finite-expansion-canonical-fixed.json');reviewpath=D/'checker-review/final-independent-review.json';review=read(reviewpath)
assert review['status']=='passed' and review['unresolved']==[] and review['ready_for_main_application']
assert review['reviewed_checker_sha256']==sha(T/'checker/check_concise.py') and review['reviewed_foundation_checker_sha256']==sha(T/'checker/check_foundation_core.py')
for package in [K/'manifest.json',R/top['canonical_package']['path'],R/top['preservation_package']['path'],R/top['prototype_packages'][0]['path']]:
 m=read(package)
 for rel,h in m['files'].items():assert sha(package.parent/rel)==h,rel
assert sha(K/'check_concise.py')==review['reviewed_checker_sha256'] and sha(K/'check_foundation_core.py')==review['reviewed_foundation_checker_sha256']
contractpath=K/'native-finite-expansion-final-contract.json';contract=read(contractpath);pre=read(K/'final-preflight.json')
assert pre['status']=='passed-sealed166-checker-preflight' and pre['checker_sha256']==review['reviewed_checker_sha256'] and pre['contract_sha256']==sha(contractpath)
assert (pre['old_route_records_preserved'],pre['old_native_datum_owner_gates_preserved'],pre['old_native_kernel_owner_gates_preserved'],pre['expanded_old_forbidden_field_updates'])==(1032,327,409,0)
assert {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}==read(B/'manifest.json')['source_sha256']
top.update(ready=True,pending=[],status='canonical-proof-and-checker-ready-awaiting-main-application',checker_package=rec(K/'manifest.json'),checker_review=rec(reviewpath),checker_contract=rec(contractpath))
top['counts'].update(selected_route_records=pre['recursive_route_records'],expected_main_core_public_theorems=pre['expected_main_core_public_theorems'],expected_fresh_foundation=pre['expected_fresh_foundation'])
top['execution_boundary']='Ready for the separately reviewed27-write application to the separate concise copy. Complete fresh main166 and isolated foundation28 audits remain required before metadata finalization. No main166 execution is claimed by this manifest.'
out.write_text(json.dumps(top,indent=2)+'\n');print(sha(out))
