"""Freeze both canonical bisector modules after exact compiled comparison."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re

D = Path(__file__).resolve().parent
R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
write = lambda p, x: p.write_text(json.dumps(x, indent=2) + '\n')
rename = lambda n: n.replace('Concise.BisectorReadoutsDraft', 'Concise.BisectorReadouts').replace(
    '_private.PairingMap.', '_private.Concise.PairingPreservingMaps.').replace(
    '_private.BisectorReadouts.', '_private.Concise.BisectorReadouts.')

assert sha(V / 'concise-audit.json') == '5af9a20e0cea92adfb916825d4ade969dbae3144ab30e2d12fba01a35fbdbdee'
sources = ['Concise/BisectorReadouts.lean', 'Concise/PairingPreservingMaps.lean']
packages = [
    ('next-bisector-readouts-checkpoint', 'manifest.json', 'BisectorReadouts.lean', 'Concise/BisectorReadouts.lean',
     'owned-axioms.json', 'source-inventory.json', 'route-config.json', 'bisector_readouts', 'Concise.BisectorReadouts'),
    ('next-pairing-map-checkpoint', 'pairing-manifest.json', 'PairingMap.lean', 'Concise/PairingPreservingMaps.lean',
     'pairing-owned-axioms.json', 'pairing-source-inventory.json', 'pairing-route-config.json', 'pairing_maps', 'Concise.PairingPreservingMaps'),
]
for stem in ['Concise/BisectorReadouts', 'Concise/PairingPreservingMaps', 'Audit', 'PairingAudit', 'Preservation']:
    assert read(D / (stem + '-result.json'))['returncode'] == 0
preservation = read(D / 'preservation-lean.json')
assert preservation['status'] == 'passed'
assert preservation['original_owned'] == preservation['canonical_owned'] == len(preservation['rows']) == 27
assert all(all(row[k] is True for k in ['type', 'body', 'universes', 'kind']) for row in preservation['rows'])
contracts, routes, signatures, predecessors = {}, [], [], []
all_owned = []
for folder, mf, draft, canonical, owned_file, inventory_file, route_file, group, module in packages:
    P = V / folder
    manifest = read(P / mf)
    for name, digest in manifest['files'].items():
        assert sha(P / name) == digest, name
    expected_source = (P / draft).read_text().replace('Concise.BisectorReadoutsDraft', 'Concise.BisectorReadouts')
    expected_source = expected_source.replace('import BisectorReadouts\n', 'import Concise.BisectorReadouts\n')
    expected_source = expected_source.replace(
        'This separate draft is not part of the current 106-source checkpoint. -/',
        'The constructions retain the existing scalar and module foundations. -/')
    assert (D / canonical).read_text() == expected_source
    old = read(P / owned_file)
    current = read(D / owned_file)
    expected = {rename(row['name']): {'kind': row['kind'], 'axioms': sorted(row['axioms'])} for row in old}
    actual = {row['name']: {'kind': row['kind'], 'axioms': sorted(row['axioms'])} for row in current}
    assert expected == actual and all(row['module'] == module for row in current)
    contracts[module] = actual
    all_owned.extend(current)
    inventory = read(P / inventory_file)
    names = [rename(n) for n in inventory['declarations']]
    headers = re.findall(r'^(?:def|theorem|lemma) ([A-Za-z0-9_]+)', (D / canonical).read_text(), re.M)
    assert names == ['Concise.BisectorReadouts.' + n for n in headers]
    for name in names:
        assert name in actual
    signatures.extend(names)
    for row in read(P / route_file):
        row = json.loads(json.dumps(row).replace('Concise.BisectorReadoutsDraft', 'Concise.BisectorReadouts'))
        row['group'] = group
        row.setdefault('forbidden_prefixes', [])
        row.setdefault('direct_body', [])
        routes.append(row)
    predecessors.append({'manifest': str(P / mf), 'sha256': sha(P / mf), 'source': draft, 'source_sha256': sha(P / draft)})
assert len(all_owned) == 27 and sum(row['kind'] == 'theorem' for row in all_owned) == 21
assert len(signatures) == len(set(signatures)) == 20
assert len(routes) == len({row['root'] for row in routes}) == 12
actual_routes = read(D / 'routes.json') + read(D / 'pairing-routes.json')
assert {row['root'] for row in actual_routes} == {row['root'] for row in routes}
for row in actual_routes:
    assert row['passed'] is True
    for path in row['required']:
        assert path['path'][0] == row['root'] and path['path'][-1] == path['target']
write(D / 'owned-contract.json', contracts)
write(D / 'main-route-config.json', routes)
write(D / 'source-inventory.json', {'sources': {p: sha(D / p) for p in sources}, 'declarations': signatures})
write(D / 'compiled-correspondence.json', {'status': 'passed', 'owned_declarations': 27,
    'all_owned_axiom_sets_preserved': True,
    'canonical_source_transform': 'Module/namespace renaming plus the one documented stale staging-header sentence replacement; all proof code otherwise identical.',
    'full_type_body_universe_kind_preservation': preservation,
    'source_named_signatures': 20, 'source_named_theorems': sum(contracts[row['module']][row['name']]['kind'] == 'theorem'
        for row in all_owned if row['name'] in signatures)})
files = [*sources, *(p.replace('.lean', '.olean') for p in sources),
    'BisectorReadouts.lean', 'BisectorReadouts.olean', 'PairingMap.lean', 'PairingMap.olean',
    'Audit.lean', 'Audit.olean', 'Audit.log', 'Audit-result.json',
    'PairingAudit.lean', 'PairingAudit.olean', 'PairingAudit.log', 'PairingAudit-result.json',
    'Preservation.lean', 'Preservation.olean', 'Preservation.log', 'Preservation-result.json',
    'Concise/BisectorReadouts.log', 'Concise/BisectorReadouts-result.json',
    'Concise/PairingPreservingMaps.log', 'Concise/PairingPreservingMaps-result.json',
    'owned-axioms.json', 'pairing-owned-axioms.json', 'owned-contract.json',
    'routes.json', 'pairing-routes.json', 'main-route-config.json',
    'preservation-lean.json', 'compiled-correspondence.json', 'source-inventory.json',
    'inputs.json', 'dependency-artifact-inputs.json', 'header-cleanup.json', 'LEAN_PATH', 'run.py', 'freeze.py',
    'independent-canonical-review.json']
files.extend(str(p.relative_to(D)) for p in sorted((D / 'before-header-cleanup').rglob('*')) if p.is_file())
review = read(D / 'independent-canonical-review.json')
assert review['status'] == 'passed'
assert review['canonical_source_sha256'] == {p: sha(D / p) for p in sources}
for p, h in review['reviewed_files'].items():
    assert sha(D / p) == h, p
result = {'status': 'passed-canonical-preservation', 'canonical_integration': False,
    'canonical_source_sha256': {p: sha(D / p) for p in sources},
    'owned_declarations': 27, 'owned_theorems': 21,
    'owned_by_module': {module: len(rows) for module, rows in contracts.items()},
    'source_named_signatures': 20, 'required_forbidden_routes': 12,
    'all_owned_types_bodies_universes_preserved': 27,
    'all_owned_axiom_sets_preserved': True, 'all_owned_builtin_memo_equal': True,
    'axiom_union': sorted({ax for row in all_owned for ax in row['axioms']}),
    'axiom_histogram': dict(Counter(','.join(sorted(row['axioms'])) or '[]' for row in all_owned)),
    'predecessors': predecessors,
    'preservation_normalization': preservation['normalization'],
    'scope': 'Exact signed bisector polynomial and pair-modulus equivalence on nonnull foci and test vectors; derived quadrance/spread consequences. Actual projective set-image covariance, including isotropic test rays, with linearity and invertibility derived for arbitrary pairing-preserving functions. Existing complex arithmetic, finite-dimensional module and quotient machinery remain. No internal geometric certificate or axiom-free scalar foundation is claimed.',
    'files': {p: sha(D / p) for p in files}}
out = D / 'manifest.json'
assert not out.exists()
write(out, result)
print(json.dumps({'manifest': str(out), 'sha256': sha(out), 'files': len(files)}, indent=2))
