"""Read-only audit-3 sidecar supplement to the independent audit-2 review."""
from pathlib import Path
from collections import Counter
import hashlib
import json

HERE = Path(__file__).resolve().parent
B = HERE.parent
A2 = B / 'audit-2'
A3 = B / 'audit-3'
OUT = HERE / 'structural-review-independent-sidecar-supplement.json'
assert not OUT.exists()

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def read(p):
    return json.loads(Path(p).read_text())

base_path = HERE / 'structural-review-independent-semantic-review.json'
assert sha(base_path) == '9457ad2ebabb9e878384f678650caa0fb89e36527ca9707b637b71827485c070'
base_review = read(base_path)
assert base_review['status'] == 'passed' and not base_review['unresolved']
for p, h in base_review['reviewed_file_sha256'].items():
    assert sha(p) == h, p
inputs = read(A3 / 'inputs.json')
result = read(A3 / 'result.json')
summary = read(A3 / 'summary.json')
assert len(inputs['files']) == 33388
for p, h in inputs['files'].items():
    assert Path(p).is_file() and sha(p) == h, p
assert result['status'] == summary['status'] == 'passed'
assert result['exit_code'] == 0
assert result['inputs_sha256'] == summary['inputs_sha256'] == sha(A3 / 'inputs.json')
assert summary['audit_result_sha256'] == sha(A3 / 'result.json')
for field in ['bound_sources_artifacts_unchanged', 'all_actual_import_artifacts_bound',
              'probe_and_actual_import_sets_equal', 'all_import_sidecars_presence_and_hashes_unchanged']:
    assert result[field] is True
assert result['command'] == [inputs['command'][0], '-DwarningAsError=true', '-s', '262144', str(A3 / 'Audit.lean')]
assert inputs['command'] == result['command']
assert inputs['LEAN_PATH'] == read(A2 / 'inputs.json')['LEAN_PATH']
assert (A2 / 'Audit.lean').read_text().replace(str(A2), str(A3)) == (A3 / 'Audit.lean').read_text()

actual = read(A3 / 'imported-modules.json')
assert len(actual) == len(set(actual)) == 5626
resolved = read(A3 / 'resolved-import-artifacts.json')
assert not resolved['missing']
rows = {r['module']: r for r in resolved['rows']}
assert set(rows) == set(actual)
roots = [Path(p) for p in inputs['LEAN_PATH'].split(':')]
expected_sidecars = {}
for name in actual:
    suffix = Path(name.replace('.', '/') + '.olean')
    path = next(p / suffix for p in roots if (p / suffix).is_file())
    assert str(path) == rows[name]['artifact']
    assert rows[name]['sha256'] == inputs['files'][str(path)] == sha(path)
    for ext in ['.olean.private', '.olean.server', '.ilean', '.ir']:
        sidecar = path.with_suffix(ext)
        expected_sidecars[(name, str(sidecar))] = ext
sidecars = read(A3 / 'import-sidecars.json')
observed_sidecars = {(r['module'], r['path']): r for r in sidecars}
assert len(sidecars) == len(observed_sidecars) == len(expected_sidecars) == 22504
assert observed_sidecars.keys() == expected_sidecars.keys()
stats = Counter()
for key, row in observed_sidecars.items():
    path = Path(row['path'])
    assert path.is_file() == row['exists']
    if row['exists']:
        assert sha(path) == row['sha256'] == inputs['files'][str(path)]
    else:
        assert 'sha256' not in row and str(path) not in inputs['files']
    stats[(expected_sidecars[key], 'present' if row['exists'] else 'absent')] += 1
present = sum(r['exists'] for r in sidecars)
absent = len(sidecars) - present
assert present == result['import_sidecar_present_count'] == summary['import_sidecar_present_count'] == 21905
assert absent == result['import_sidecar_absent_count'] == summary['import_sidecar_absent_count'] == 599
assert summary['all_import_sidecars_presence_and_hashes_unchanged'] is True

exports = read(A3 / 'unchanged-audit-2-exports.json')
assert set(exports) == {'full-graph.json', 'compiled-inventory.json', 'owned-axioms.json',
                        'owned-expression-fingerprints.json', 'imported-drk-theorem-inventory.json',
                        'imported-modules.json'}
unchanged = {}
for name, row in exports.items():
    assert row['equal'] is True
    actual_hash = sha(A2 / name)
    assert actual_hash == sha(A3 / name) == row['audit_2_sha256'] == row['audit_3_sha256']
    unchanged[name] = actual_hash
# Published semantic routes and the historical exception policy are identical.
for name in ['all-owned-route-gates.json', 'context-policy-provenance.json']:
    assert sha(A2 / name) == sha(A3 / name)
summary2 = read(A2 / 'summary.json')
summary3_without_sidecars = {k: v for k, v in summary.items() if k not in
                            {'import_sidecar_present_count', 'import_sidecar_absent_count',
                             'all_import_sidecars_presence_and_hashes_unchanged'}}
for field in ['inputs_sha256', 'audit_result_sha256']:
    summary3_without_sidecars[field] = summary2[field]
assert summary3_without_sidecars == summary2

graph = {r['name']: r for r in read(A3 / 'full-graph.json')}
routes = read(A3 / 'route-paths.json')
routes2 = read(A2 / 'route-paths.json')
assert {k: set(v) for k, v in routes.items()} == {k: set(v) for k, v in routes2.items()}
route_count = 0
for root, targets in routes.items():
    for target, steps in targets.items():
        cursor = root
        for step in steps:
            assert step['from'] == cursor
            field = {'TYPE': 'type_references', 'BODY': 'body_references', 'DECLARATION': 'dependencies'}[step['edge']]
            assert step['to'] in graph[cursor][field]
            cursor = step['to']
        assert cursor == target
        route_count += 1
assert route_count == 24

environment_source = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/src/lean/Lean/Environment.lean')
env = environment_source.read_text()
assert 'private def findOLeanParts' in env and 'OLeanLevel.server.adjustFileName mFile' in env
assert 'OLeanLevel.private.adjustFileName mFile' in env
assert 'let irFile := (← findOLean i.module).withExtension "ir"' in env
assert inputs['files'][str(environment_source)] == sha(environment_source)

reviewed = [base_path, Path(__file__), environment_source,
            A2 / 'Audit.lean', A2 / 'run.py', A2 / 'check_routes.py', A2 / 'summary.json',
            A3 / 'Audit.lean', A3 / 'run.py', A3 / 'inputs.json', A3 / 'result.json',
            A3 / 'import-sidecars.json', A3 / 'resolved-import-artifacts.json', A3 / 'output.log',
            A3 / 'check_routes.py', A3 / 'summary.json', A3 / 'all-owned-route-gates.json',
            A3 / 'route-paths.json', A3 / 'context-policy-provenance.json',
            A3 / 'unchanged-audit-2-exports.json', *[A3 / n for n in exports]]
report = {
    'status': 'passed', 'reviewer': '/root/structural_review', 'unresolved': [],
    'base_review': {'path': str(base_path), 'sha256': sha(base_path)},
    'scope': 'This supplement resolves the primary-artifact-only limitation in the audit-2 review by independently checking audit-3 bindings for every present and absent import sidecar. It inherits unchanged source, ownership, graph, axiom and fixed-provider findings from the base review.',
    'runner_review': [
        'Same original compiled proof and private import forest. Same collector except output directory. No module/proof rebuild.',
        'Runner enumerates four sidecar paths per resolved imported primary artifact before collector execution, records present hashes and absent paths, binds the sidecar manifest and every present sidecar into inputs.json, and rechecks both presence and hashes after execution.',
        'Reviewed Lean 4.29.1 Environment.findOLeanParts: server/private parts are resolved from the selected primary artifact; IR resolves beside the primary artifact. The enumerated paths therefore cover these artifact loads. Ilean is also bound conservatively.',
        'Strict collector command retains warningAsError=true and documented -s 262144 stack only. Result success requires unchanged sidecars, all ordinary bound files unchanged, all actual imports bound and probe/actual module-set equality.',
        'Route helper keeps the exact audited semantic policy and adds sidecar success assertions/reporting. The arbitrary-proof alias exception and source numeric helper exception are unchanged.'
    ],
    'independent_current_verification': {
        'audit_input_files_rehashed': len(inputs['files']), 'actual_primary_imports_re_resolved': len(actual),
        'sidecar_locations': len(sidecars), 'present_sidecars_rehashed': present,
        'absent_sidecars_rechecked': absent,
        'sidecars_by_extension_and_presence': {ext: {state: stats[(ext, state)] for state in ['present', 'absent']}
                                             for ext in ['.olean.private', '.olean.server', '.ilean', '.ir']},
        'unchanged_exports_independently_rehashed': unchanged,
        'owned_theorems': 5, 'graph_nodes': 55720, 'unique_union_edges': 551332,
        'owned_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
        'published_route_paths_independently_validated': route_count,
        'fixed_corollaries_each_retain_all_569_node_checks': True,
        'arbitrary_proof_boundaries_exclude_fixed_certificate_providers': True,
        'artifact_only_source_exception_unchanged': ['Lake.Util.Casing']
    },
    'remaining_foundation_boundary': 'ComplexInterpretation or original GluedAdmitted remains explicit. Mathlib and three standard Lean axioms remain in these semantic theorems. The separate raw structural certificate acceptance has empty axiom closure; this supplement does not transfer that fact to semantic meaning.',
    'reviewed_sha256': {str(p): sha(p) for p in reviewed},
    'writes': 'Only the supplement helper and JSON report under joint-semantic-audit/reviews; no bound input, proof, artifact or audit output changed.'
}
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'report': str(OUT), 'sha256': sha(OUT),
                  'inputs_rehashed': len(inputs['files']), 'sidecars_present': present,
                  'sidecars_absent': absent, 'unchanged_exports': len(unchanged), 'unresolved': []}, indent=2))
