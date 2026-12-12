"""Independent read-only source and completed-evidence review for root candidate."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
B = R / 'verification/work-calibration-bisector/bisectors'
D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
oldns = 'Concise.BisectorReadoutsDraft'
newns = 'Concise.BisectorReadouts'
old_sources = {
    'Concise/BisectorReadouts.lean': R/'verification/next-bisector-readouts-checkpoint/BisectorReadouts.lean',
    'Concise/PairingPreservingMaps.lean': R/'verification/next-pairing-map-checkpoint/PairingMap.lean',
}
expected_hashes = {
    'Concise/BisectorReadouts.lean': 'c4fc69326977335d504c4826f3c1a8552a26980084b7fdb808b9421bfc77b145',
    'Concise/PairingPreservingMaps.lean': '209f77b3636a6cf15499dad84492647f7dfe34f33140f1c8055fb440e4a57af2',
}
for name, original in old_sources.items():
    text = original.read_text().replace(oldns,newns).replace('import BisectorReadouts\n','import Concise.BisectorReadouts\n')
    if name.endswith('/BisectorReadouts.lean'):
        text = text.replace('This separate draft is not part of the current 106-source checkpoint. -/',
                            'The constructions retain the existing scalar and module foundations. -/')
    assert (B/name).read_text() == text
    assert sha(B/name) == expected_hashes[name]
stems = ['Concise/BisectorReadouts','Concise/PairingPreservingMaps','Audit','PairingAudit','Preservation']
for stem in stems:
    assert read(B/(stem+'-result.json'))['returncode'] == 0
stamp = lambda stem: (B/(stem+'-result.json')).stat().st_mtime_ns
assert stamp('Concise/PairingPreservingMaps') > stamp('Concise/BisectorReadouts')
assert stamp('Audit') > stamp('Concise/BisectorReadouts')
assert stamp('PairingAudit') > stamp('Concise/PairingPreservingMaps')
assert stamp('Preservation') > stamp('Concise/PairingPreservingMaps')
preservation = read(B/'preservation-lean.json')
assert preservation['status'] == 'passed' and preservation['original_owned'] == preservation['canonical_owned'] == 27
assert len(preservation['rows']) == 27
assert all(all(row[k] for k in ['type','body','universes','kind']) for row in preservation['rows'])
normalize = lambda n: n.replace(oldns,newns).replace('_private.PairingMap.','_private.Concise.PairingPreservingMaps.').replace('_private.BisectorReadouts.','_private.Concise.BisectorReadouts.')
configs = [
    ('owned-axioms.json','routes.json',10,9,'next-bisector-readouts-checkpoint','owned-axioms.json'),
    ('pairing-owned-axioms.json','pairing-routes.json',17,12,'next-pairing-map-checkpoint','pairing-owned-axioms.json'),
]
for ownedfile,routefile,count,theorems,oldfolder,oldfile in configs:
    rows = read(B/ownedfile)
    assert len(rows) == len({r['name'] for r in rows}) == count
    assert sum(r['kind']=='theorem' for r in rows) == theorems
    assert all(set(r['axioms'])=={'Classical.choice','Quot.sound','propext'} for r in rows)
    original = read(R/'verification'/oldfolder/oldfile)
    assert {normalize(r['name']):(r['kind'],sorted(r['axioms'])) for r in original} == {
        r['name']:(r['kind'],sorted(r['axioms'])) for r in rows}
    routes = read(B/routefile)
    assert len(routes) == len({r['root'] for r in routes}) == 6
    for route in routes:
        assert route['passed'] is True
        for item in route['required']:
            assert item['path'][0] == route['root'] and item['path'][-1] == item['target']
reviewed = [B/p for p in expected_hashes]
reviewed += [B/(stem+suffix) for stem in stems for suffix in ['.lean','-result.json','.log']]
reviewed += [B/p for p in ['owned-axioms.json','pairing-owned-axioms.json','routes.json','pairing-routes.json','preservation-lean.json',
                         'Concise/BisectorReadouts.olean','Concise/PairingPreservingMaps.olean','BisectorReadouts.olean','PairingMap.olean']]
result = {
    'status':'passed',
    'time_utc':datetime.now(timezone.utc).isoformat(),
    'canonical_source_sha256':expected_hashes,
    'reviewed_files':{str(p):sha(p) for p in reviewed},
    'checks_passed':[
        'The two final sources are exactly the frozen predecessors under explicit namespace/import rewrites plus one nonsemantic staging-comment replacement in BisectorReadouts.',
        'Fresh strict result files pass for both source modules and all three audits; audit result timestamps follow the relevant rebuilt source artifacts after the comment cleanup.',
        'All27 compiled owned declarations preserve normalized types, bodies, universe parameters and kinds; old private namespaces are renamed and only binder names/Expr metadata ignored.',
        'All27 owned declarations retain standard-three axiom sets with builtin/memo agreement; the10+17 owners,9+12 theorem constants and6+6 full dependency routes reconcile with frozen predecessors.',
        'Equal-pair-modulus requires precisely nonnull signed foci and nonnull test self-pairing; the derived quadrance and point-line-spread consequences retain those domains on both signs.',
        'The arbitrary input map has only an all-pairs signed-Hermitian preservation premise. Linear recovery gives a left inverse; finite-dimensional endomorphism injectivity/surjectivity derives linearity and bijectivity, and the constructed equivalence applies as the original map.',
        'Covariance is equality of images of actual projective bisector sets, proved in both directions using inverse representatives. Isotropic nonzero test rays are included; no chart/ball restriction is imposed.',
        'Existing complex scalar arithmetic, module/finite-dimensional machinery and projectivization remain; no empty-axiom geometry or whole internal ProofMember certificate is claimed.',
    ],
    'scope':'Independent read-only review of source mathematics, transformations, audit configuration and completed evidence. Reviewer did not rerun Lean; root owns fresh build/audit execution. This is not a main-checkpoint or source-ledger promotion.',
    'findings':[],
    'main_changes':False,
    'review_script_sha256':sha(Path(__file__)),
}
output = D/'independent-canonical-review.json'
assert not output.exists()
output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'path':str(output),'sha256':sha(output),'status':result['status']},indent=2))
