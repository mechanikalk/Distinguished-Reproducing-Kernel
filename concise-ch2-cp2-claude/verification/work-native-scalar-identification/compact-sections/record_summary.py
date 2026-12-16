"""Bind the stable seven-module reconstruction to its bounded strict inventory."""
from collections import Counter
import hashlib
import json
from pathlib import Path

P = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {
    'NativeCompactSectionCore': '0002',
    'NativeCompactSectionPairing': '0002',
    'NativeCompactSectionPositive': '0002',
    'NativeCompactInterpolation': '0004',
    'NativeCompactKernelSpan': '0002',
    'NativeCompactGeneratedSections': '0002',
    'NativeCompactSectionIdentification': '0002',
    'CompactSectionAxioms': '0002',
}
pins = {}
cohort = []
def bind(p, expected=None):
    p = Path(p).resolve()
    actual = sha(p)
    assert expected is None or actual == expected, (str(p), expected, actual)
    pins[str(p)] = actual
    return actual

for module, attempt in selected.items():
    base = P / 'builds' / module / attempt
    result = json.loads((base / 'result.json').read_text())
    inputs = json.loads((base / 'inputs.json').read_text())
    assert result['status'] == 'passed' and result['exit_code'] == 0 and result['inputs_unchanged']
    assert result['command'] == inputs['command']
    assert '-DwarningAsError=true' in result['command']
    bind(P / f'{module}.lean', result['source_sha256'])
    bind(base / f'{module}.lean', result['source_sha256'])
    bind(P / f'{module}.olean', result['artifact_sha256'])
    bind(result['artifact'], result['artifact_sha256'])
    bind(base / 'inputs.json', result['inputs_sha256'])
    bind(base / 'output.log', result['output_log_sha256'])
    bind(inputs['command'][0], inputs['compiler_sha256'])
    bind(base / 'deps.stdout')
    bind(base / 'deps.stderr')
    for path, digest in result['dependencies'].items():
        bind(path, digest)
    cohort.append({
        'module': module, 'role': 'inventory' if module == 'CompactSectionAxioms' else 'proof',
        'source_sha256': result['source_sha256'], 'artifact_sha256': result['artifact_sha256'],
        'build': str(base / 'result.json'), 'build_sha256': bind(base / 'result.json'),
    })

inventory = json.loads((P / 'owned-axioms.json').read_text())
assert inventory['status'] == 'passed'
expected_modules = set(selected) - {'CompactSectionAxioms'}
assert set(inventory['owned_modules']) == expected_modules
assert set(row['module'] for row in inventory['rows']) == expected_modules
assert inventory['owned_count'] == len(inventory['rows'])
assert inventory['theorem_count'] == sum(row['is_theorem'] for row in inventory['rows'])
assert not any(n.startswith(('Mathlib', 'Drk')) for n in inventory['actual_imports'])
for row in inventory['rows']:
    assert set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
for name in ['owned-axioms.json', 'README.md', 'interpolation-handoff.json',
             'record_interpolation_handoff.py', 'record_summary.py']:
    bind(P / name)
bind(P.parent / 'run_lean.py')
summary = {
    'status': 'strict-builds-and-complete-owned-builtin-axiom-inventory-passed',
    'owned_count': inventory['owned_count'], 'theorem_count': inventory['theorem_count'],
    'module_counts': dict(sorted(Counter(row['module'] for row in inventory['rows']).items())),
    'axiom_distribution': dict(sorted(Counter(','.join(sorted(row['axioms'])) or '[]'
                                             for row in inventory['rows']).items())),
    'actual_import_count': len(inventory['actual_imports']),
    'Mathlib_Drk_imports_absent': True, 'cohort': cohort,
    'scope': [
        'Exact original native compact cubic kernel and finite row presentations over the constructed Gaussian-rational field.',
        'Original ten monomials, positive weights, rational interior probes and inverse interpolation table are used; no dimension or spanning hypothesis.',
        'Actual row-response quotient has derived group/scaling laws, explicit coefficient inverse, canonical ten interior rows, positive reproducing pairing and candidate-pairing uniqueness.',
        'Original Generated predicate is characterized by global equality to ten-sample reconstruction; arbitrary-function membership decidability is not claimed.',
        'No primitive full-datum uniqueness, full complex-carrier selection, noncompact analytic completion, or elimination of Lean foundational axioms is claimed.',
        'All owned builtin axiom closures and actual module imports are checked; source/snapshot/artifact/compiler/direct imports are rehashed. No new full transitive graph or external artifact-forest audit is claimed.',
    ],
    'reviewed_files': dict(sorted(pins.items())),
}
out = P / 'summary.json'
assert not out.exists(), 'Preserve an existing summary; do not overwrite it.'
out.write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
print(json.dumps({'path': str(out), 'sha256': sha(out),
                  'owned': inventory['owned_count'], 'theorems': inventory['theorem_count'],
                  'axioms': summary['axiom_distribution'], 'pins': len(pins)}))
