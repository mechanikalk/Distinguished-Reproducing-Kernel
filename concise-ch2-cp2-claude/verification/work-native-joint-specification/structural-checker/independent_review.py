from pathlib import Path
import collections
import hashlib
import json
import re

D = Path(__file__).resolve().parent
J = D.parent
A = D / 'audit'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())

cohort = read(D / 'source-cohort.json')['modules']
build_reviews = []
for name, row in cohort.items():
    source, artifact = D / (name + '.lean'), D / (name + '.olean')
    build = D / row['build']
    result, inputs = read(build / 'result.json'), read(build / 'inputs.json')
    assert result['status'] == 'passed' and result['exit_code'] == 0
    assert result['bound_inputs_unchanged']
    assert sha(source) == row['source_sha256'] == result['source_sha256']
    assert sha(artifact) == row['artifact_sha256'] == result['artifact_sha256']
    assert sha(build / 'result.json') == row['build_result_sha256']
    assert sha(build / 'inputs.json') == result['inputs_sha256']
    assert sha(build / 'source.lean') == sha(source)
    assert not re.search(r'\b(sorry|axiom|native_decide|admit)\b', source.read_text())
    changed = [path for path, digest in inputs['files'].items()
               if not Path(path).is_file() or sha(Path(path)) != digest]
    # The first computational build over-bound an unfinished correctness source
    # that it did not import. Its final source and its entire current audit are
    # separately pinned. Retain this drift rather than claiming all old pins hold.
    if name == 'NativeJointStructuralEquality':
        assert changed == [str(D / 'NativeJointStructuralEqualityCorrect.lean')]
        assert source.read_text().splitlines()[0] == 'import NativeJointDecidable'
    else:
        assert changed == []
    build_reviews.append({'module': name, 'build': row['build'],
                          'historical_current_path_drift': changed})

result = read(A / 'result.json')
assert result['status'] == 'passed' and result['exit_code'] == 0
assert result['bound_sources_artifacts_unchanged'] and result['all_actual_import_artifacts_bound']
assert not result['forbidden_module_imports']
assert sha(A / 'inputs.json') == result['inputs_sha256']
for path, digest in read(A / 'inputs.json')['files'].items():
    assert sha(Path(path)) == digest, path
resolved = read(A / 'resolved-import-artifacts.json')
assert not resolved['missing']
assert len(resolved['rows']) == result['imported_modules']
for row in resolved['rows']:
    assert sha(Path(row['artifact'])) == row['sha256']
assert {row['module'] for row in resolved['rows']} == set(read(A / 'imported-modules.json'))

transform = read(D / 'checker-transformation.json')
old = (J / 'boolean-checker/NativeJointBooleanChecker.lean').read_text()
new = (D / 'NativeJointStructuralChecker.lean').read_text()
assert sha(J / 'boolean-checker/NativeJointBooleanChecker.lean') == transform['old_source_sha256']
assert sha(D / 'NativeJointStructuralChecker.lean') == transform['new_source_sha256']
old_body = old[old.index('def checkTyped'):old.index('end Concise')].strip()
new_body = new[new.index('def checkTyped'):new.index('end Concise')].strip()
assert len(transform['changes']) == 9
for change in transform['changes']:
    assert change['before'] in old_body
    old_body = old_body.replace(change['before'], change['after'], 1)
assert old_body == new_body
tags = re.findall(r'^  \| \.([A-Za-z]+)', new_body, re.MULTILINE)
assert len(tags) == len(set(tags)) == 22

graph = read(A / 'full-graph.json')
nodes = {row['name']: row for row in graph}
assert len(nodes) == len(graph)
assert all(row['kind'] != 'missing' for row in graph)
assert all(dep in nodes for row in graph for dep in row['dependencies'])
assert all(not row['module'].startswith(('Mathlib', 'Drk')) for row in graph)
assert all(not any(word in row['module'] for word in ('Certificate', 'Sentence', 'Specification', 'CombinedCore')) for row in graph)
owned = read(A / 'owned-axioms.json')
inventory = read(A / 'compiled-inventory.json')
assert sorted(inventory) == sorted(row['name'] for row in owned['rows'])
assert len(set(inventory)) == len(inventory) == owned['owned_count']
assert owned['graph_nodes'] == len(graph)
assert owned['graph_edges'] == sum(len(row['dependencies']) for row in graph)

def closure(name):
    seen, todo = set(), [name]
    while todo:
        node = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        todo.extend(nodes[node]['dependencies'])
    return seen

for row in owned['rows']:
    axes = sorted(name for name in closure(row['name']) if nodes[name]['kind'] == 'axiom')
    assert axes == sorted(row['builtin_axioms']) == sorted(row['memoized_axioms'])
    assert set(axes) <= {'propext', 'Quot.sound'}
core_rows = [row for row in owned['rows'] if row['module'] in
             {'NativeJointStructuralEquality', 'NativeJointStructuralChecker'}]
assert len(core_rows) == 24 and all(not row['builtin_axioms'] for row in core_rows)
assert all(not any(nodes[n]['module'].endswith(('Correct', 'Soundness', 'Equivalence', 'Checks'))
                   for n in closure(row['name'])) for row in core_rows)

routes = []
for row in owned['rows']:
    if row['name'].count('.') == 2 and row['name'].startswith(('Concise.NativeJointStructuralChecker.',
                               'Concise.NativeJointStructuralCheckerChecks.',
                               'Concise.NativeJointStructuralEquality.')):
        seen = closure(row['name'])
        routes.append({'name': row['name'], 'kind': row['kind'],
                       'axioms': row['builtin_axioms'], 'closure_count': len(seen),
                       'modules': sorted({nodes[n]['module'] for n in seen})})
assert len(routes) == 28
(A / 'selected-routes.json').write_text(json.dumps(routes, indent=2) + '\n')

summary = {
    'status': 'passed-independent-source-and-audit-review',
    'modules': len(cohort), 'owned_declarations': len(inventory),
    'owned_theorems': sum(row['kind'] == 'theorem' for row in owned['rows']),
    'graph_nodes': len(graph), 'graph_edges': owned['graph_edges'],
    'actual_imported_modules': len(resolved['rows']), 'selected_routes': len(routes),
    'core_declarations_with_empty_axiom_sets': len(core_rows),
    'axiom_histogram': {','.join(k) or '[]': v for k, v in collections.Counter(
        tuple(row['builtin_axioms']) for row in owned['rows']).items()},
    'exact_comparison_replacements': 9, 'logical_constructors_preserved': tags,
    'strict_build_reviews': build_reviews,
    'source_review': [
        'Raw term equality compares every constructor tag, child in order, variable index and annotated type.',
        'Typed erasure is injective because exact elaboration after erasure recovers the original typed term and formula.',
        'All nine typed formula comparisons are equivalent to original decidable equality.',
        'All other checkTyped and check definition text is byte-identical after those nine substitutions.',
        'checkTyped_eq_boolean quantifies over arbitrary rule inference, typing context, premise context, target and proof.',
        'check_eq_old is a proved composition with the frozen Boolean equivalence; soundness retains arbitrary RuleSound.',
        'The whole graph contains no fixed target, datum sentence, certificate provider or model-specific inference.',
        'Tests include all existing Boolean checker examples and nine discriminating structural comparisons.'
    ],
    'limits': [
        'Correctness and soundness theorems use propext and Quot.sound; computational core and direct tests have empty axiom sets.',
        'Generated equation owners include declarations with prior-module namespace prefixes; no raw-body preservation of imported generated variants is claimed.',
        'The initial equality core build over-bound an unused correctness source later revised; its final core and final audit inputs are unchanged.',
        'This verifies a general checker optimization, not the full fixed datum certificate or its primitive foundations.'
    ],
    'unresolved': [], 'original_written': False, 'main_written': False
}
(D / 'independent-review.json').write_text(json.dumps(summary, indent=2) + '\n')
(A / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({'status': summary['status'], 'review_sha256': sha(D / 'independent-review.json'),
                  'owned': len(inventory), 'graph': len(graph), 'routes': len(routes)}, indent=2))
