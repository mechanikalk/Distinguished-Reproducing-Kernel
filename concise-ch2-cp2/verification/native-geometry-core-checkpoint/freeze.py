from pathlib import Path
import argparse, collections, hashlib, json, shutil

D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
parser = argparse.ArgumentParser()
parser.add_argument('--auditor-review', required=True, type=Path)
args = parser.parse_args()
assert not (D / 'manifest.json').exists(), 'Never rewrite an existing frozen manifest'
inputs = read(D / 'audit-inputs.json')
for name, digest in inputs.items():
    assert sha(D / name) == digest, name
result = read(D / 'Audit-result.json')
assert result['exit_code'] == 0 and result['all_bound_files_unchanged'] is True
assert result['inputs_sha256'] == sha(D / 'audit-inputs.json')
assert '-DwarningAsError=true' in result['command']
for module, attempt in [('NativeGeometryCore', 3), ('NativeQuadranceCore', 2)]:
    build = read(D / f'{module}-compile-{attempt}-result.json')
    assert build['exit_code'] == 0 and build['source_unchanged'] is True
    assert build['source_sha256'] == sha(D / f'{module}.lean')
    assert build['artifact_sha256'] == sha(D / f'{module}.olean')
    assert '-DwarningAsError=true' in build['command']
audit = read(D / 'owned-axioms.json')
rows = audit['rows']
assert audit['status'] == 'passed' and audit['axiom_union'] == []
assert audit['owned_count'] == len(rows) == len({r['name'] for r in rows}) == 379
assert all(r['equal'] is True and r['builtin_axioms'] == r['memoized_axioms'] == [] for r in rows)
assert dict(collections.Counter(r['module'] for r in rows)) == {'NativeGeometryCore': 347, 'NativeQuadranceCore': 32}
assert audit['lean_version'] == '4.29.1'
assert audit['lean_githash'] == 'f72c35b3f637c8c6571d353742168ab66cc22c00'
contract = read(D / 'owned-contract.json')
assert contract['rows'] == [{'name': r['name'], 'module': r['module'], 'kind': r['kind'], 'expected_axioms': []} for r in rows]
graph = read(D / 'full-axiom-graph.json')
names = {r['name'] for r in graph}
assert len(names) == len(graph) == audit['full_graph_nodes']
assert all(r['name'] in names for r in rows)
assert all(n in names for r in graph for n in r['dependencies'])
assert sum(len(r['dependencies']) for r in graph) == audit['full_graph_edges']
assert not any(n.startswith(('Mathlib', 'Concise.')) for n in read(D / 'imported-modules.json'))
scope = read(D / 'scope.json')
for name, digest in scope['evidence'].items():
    assert sha(D / name) == digest, name
source_review = D.parent / 'semantics/core-target-source-review.json'
assert sha(source_review) == '533b695e86ae60c211bdc180d0116d4a0c18959736f743455cbb6f1e22a7e906'
for name, digest in read(source_review)['reviewed_sha256'].items():
    assert sha(D / name) == digest, name
reviews = {'source-scope-review.json': source_review, 'auditor-review.json': args.auditor_review.resolve()}
(D / 'reviews').mkdir(exist_ok=True)
review_origins = {}
for filename, original in reviews.items():
    data = read(original)
    assert data['status'].startswith('passed') and not data.get('unresolved', [])
    shutil.copy2(original, D / 'reviews' / filename)
    assert sha(original) == sha(D / 'reviews' / filename)
    review_origins[filename] = {'original_path': str(original), 'sha256': sha(original)}
files = {str(p.relative_to(D)): sha(p) for p in sorted(D.rglob('*')) if p.is_file() and p.name != 'manifest.json' and '__pycache__' not in p.parts}
manifest = {
    'status': 'passed-private-native-geometry-core',
    'promotion': 'unpromoted; no main or original files changed by this package',
    'source_modules': ['NativeGeometryCore', 'NativeQuadranceCore'],
    'source_sha256': {n: sha(D / f'{n}.lean') for n in ['NativeGeometryCore', 'NativeQuadranceCore']},
    'artifact_sha256': {n: sha(D / f'{n}.olean') for n in ['NativeGeometryCore', 'NativeQuadranceCore']},
    'owned_count': 379, 'owned_theorems': sum(r['kind'] == 'theorem' for r in rows),
    'owned_builtin_and_memo_axiom_union': [],
    'full_graph_nodes': audit['full_graph_nodes'], 'full_graph_edges': audit['full_graph_edges'],
    'scope': {'path': 'scope.json', 'sha256': sha(D / 'scope.json')},
    'failed_initial_attempt_preserved': True,
    'review_origins': review_origins,
    'files': files,
}
(D / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({'manifest': str(D / 'manifest.json'), 'sha256': sha(D / 'manifest.json'), 'file_count': len(files), 'owned_count': 379, 'owned_theorems': manifest['owned_theorems']}))
