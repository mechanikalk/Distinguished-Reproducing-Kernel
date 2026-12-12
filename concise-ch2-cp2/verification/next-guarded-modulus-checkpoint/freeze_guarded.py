from pathlib import Path
import datetime,hashlib,json,re
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda f:json.loads((D/f).read_text())
assert sha(D/'GuardedModulus.lean')=='706430d3b6a0252020f75ebf5b9040c108dbf7349a64bf452207fdb5856a4fb7'
assert sha(D/'manifest.json')=='7f60700047e0bd56af95d8a9093b253fa743b6bc58ffa0f49a078ac13170ec73'
for f in ('GuardedModulus-result.json','GuardedAudit-result.json'):
 assert load(f)['returncode']==0,f
assert not (D/'GuardedModulus.log').read_text().strip()
rows=load('guarded-owned-axioms.json');routes=load('guarded-routes.json');inventory=load('guarded-source-inventory.json')
assert len(inventory)==6
assert len(rows)>=6 and len(routes)==4 and all(r['passed'] for r in routes)
assert all(set(r['axioms'])<= {'propext','Classical.choice','Quot.sound'} for r in rows)
log=(D/'GuardedAudit.log').read_text()
assert f'All {len(rows)} owned declarations standard-three-only; builtin/memo exact; 4 routes passed' in log
assert 'error:' not in log and 'warning:' not in log
for n in inventory:
 assert n['name'] in log,n['name']
reviewpath=Path('/private/tmp/CH2StructuralMembershipRoot/guarded-modulus-source-review.json')
review=json.loads(reviewpath.read_text())
assert review['status']=='passed-independent-source-scope-review' and not review['findings']
assert review['source_sha256']=='706430d3b6a0252020f75ebf5b9040c108dbf7349a64bf452207fdb5856a4fb7'
assert sha(reviewpath)=='e7076dd51c279a3ee54633862632f8188cfb2152947e7a29685b2b56809355ee'
files=['GuardedModulus.lean','GuardedModulus.olean','GuardedModulus.log','GuardedModulus-result.json','GuardedAudit.lean','GuardedAudit.log','GuardedAudit-result.json','guarded-owned-axioms.json','guarded-routes.json','guarded-route-config.json','guarded-source-inventory.json','guarded-source-locators.json','guarded-source-scope.md','inherited-domain-review.md','manifest.json','LogDomain.lean','LogDomain.olean','dependency-pins.json','LEAN_PATH','run.py','prepare_guarded_audit.py','freeze_guarded.py']
manifest={
 'status':'private-strict-compile-owned-axiom-and-route-audit-passed-frozen',
 'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'namespace':'Concise.GuardedModulusDraft',
 'source_sha256':sha(D/'GuardedModulus.lean'),
 'source_declarations':len(inventory),'source_theorems':len(inventory),
 'owned_declarations':len(rows),'owned_theorems':sum(r['kind']=='theorem' for r in rows),
 'axiom_union':sorted(set(a for r in rows for a in r['axioms'])),
 'all_owned_builtin_memo_equal':True,'required_forbidden_routes':len(routes),'signature_queries':len(inventory),
 'source_target':{'id':'CDI:normalized-kernel-contrasts:proposition:kernel-modulus-from-pair-modulus','lines':[1220,1233]},
 'full_scope_proved':'Actual non-log modulus formulas for every compact affine pair and every exact noncompact Ball pair, including compact zero overlap.',
 'guarded_scope_proved':'Signed ordinary finite-log equality on both physical faces with signedDenominator != 0. Exact necessity for positive logarithm arguments comes from frozen LogDomain; Ball automatically supplies the guard.',
 'source_status':'Unqualified whole source assertion remains open as ordinary-log wording; no ledger/status mutation. No all-pairs extended-real interpretation is supplied.',
 'boundaries':['No contradiction inferred from totalized Real.log 0','No tensor or independent Riemannian path-length claim','No internal ProofMember certificate or scalar/analytic foundation elimination','No main source/cache/staging/docs/ledger changes'],
 'previous_frozen_package':{'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json')},
 'independent_review':{'path':str(reviewpath),'sha256':sha(reviewpath),'status':'passed-read-only'},
 'artifacts':{str(D/f):sha(D/f) for f in files}
}
p=D/'guarded-manifest.json';p.write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'owned':len(rows),'theorems':manifest['owned_theorems'],'routes':len(routes)},indent=2))
