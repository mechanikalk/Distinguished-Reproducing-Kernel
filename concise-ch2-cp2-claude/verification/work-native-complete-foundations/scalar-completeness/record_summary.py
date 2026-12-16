"""Bind the strict concrete Cauchy scalar uniform completeness construction and its bounded owned inventory."""
from collections import Counter
import hashlib
import json
from pathlib import Path

P = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {'NativeCauchyScalarUniformity':'0002', 'NativeCauchyScalarComplete':'0001',
            'ScalarCompletenessAxioms':'0001'}
pins, cohort = {}, []
def bind(p, expected=None):
    p = Path(p).resolve()
    actual = sha(p)
    assert expected is None or actual == expected, (str(p), expected, actual)
    pins[str(p)] = actual
    return actual

for module, attempt in selected.items():
    base = P/'builds'/module/attempt
    result = json.loads((base/'result.json').read_text())
    inputs = json.loads((base/'inputs.json').read_text())
    assert result['status']=='passed' and result['exit_code']==0 and result['inputs_unchanged']
    assert result['command']==inputs['command'] and '-DwarningAsError=true' in result['command']
    bind(P/f'{module}.lean', result['source_sha256'])
    bind(base/f'{module}.lean', result['source_sha256'])
    bind(P/f'{module}.olean', result['artifact_sha256'])
    bind(result['artifact'], result['artifact_sha256'])
    bind(base/'inputs.json', result['inputs_sha256'])
    bind(base/'output.log', result['output_log_sha256'])
    bind(inputs['command'][0], inputs['compiler_sha256'])
    bind(base/'deps.stdout'); bind(base/'deps.stderr')
    for path, digest in result['dependencies'].items():
        bind(Path(path) if Path(path).is_absolute() else Path(inputs['cwd'])/path, digest)
    cohort.append({'module':module, 'role':'inventory' if module=='ScalarCompletenessAxioms' else 'proof',
                   'source_sha256':result['source_sha256'], 'artifact_sha256':result['artifact_sha256'],
                   'build':str(base/'result.json'), 'build_sha256':bind(base/'result.json')})

inventory = json.loads((P/'owned-axioms.json').read_text())
assert inventory['status']=='passed'
expected = set(selected)-{'ScalarCompletenessAxioms'}
assert set(inventory['owned_modules'])==expected
assert set(r['module'] for r in inventory['rows'])==expected
assert inventory['owned_count']==len(inventory['rows'])
assert inventory['theorem_count']==sum(r['is_theorem'] for r in inventory['rows'])
assert not any(n.startswith(('Mathlib','Drk')) for n in inventory['actual_imports'])
for row in inventory['rows']:
    assert set(row['axioms']) <= {'propext','Quot.sound','Classical.choice'}
for name in ['owned-axioms.json','README.md','record_summary.py']:
    bind(P/name)
bind(P.parent/'run_lean.py')
summary = {
    'status':'strict-builds-and-complete-owned-builtin-axiom-inventory-passed',
    'owned_count':inventory['owned_count'], 'theorem_count':inventory['theorem_count'],
    'module_counts':dict(sorted(Counter(r['module'] for r in inventory['rows']).items())),
    'axiom_distribution':dict(sorted(Counter(','.join(sorted(r['axioms'])) or '[]'
                                            for r in inventory['rows']).items())),
    'actual_import_count':len(inventory['actual_imports']), 'Mathlib_Drk_imports_absent':True,
    'cohort':cohort,
    'scope':[
        'An intrinsic rational uniform-neighborhood relation on the actual Gaussian Cauchy quotient is defined by existential representative witnesses, not an assumed metric.',
        'Representative transport, symmetry, monotonicity, controlled triangle, separation, Gaussian embedding density and uniqueness of limits are proved.',
        'Every class-Cauchy sequence has a constructed unique limit: Gaussian approximants at radii 1/(n+1) form an ordinary Cauchy sequence and its actual quotient class is the limit.',
        'The induced Cauchy notion on embedded Gaussian sequences is proved equivalent to the original rational squared-norm Cauchy notion.',
        'No metric value, completeness interface, full original complex identification, section-space completeness or primitive whole-datum uniqueness is supplied or asserted.',
        'All earlier checkpoint sources/artifacts are unchanged. This inventory owns only the two new modules including generated helpers; measured Lean axioms remain.',
        'Bounded strict/builtin-axiom evidence does not claim a new complete external artifact-forest or type/body graph audit.'
    ],
    'reviewed_files':dict(sorted(pins.items()))
}
out = P/'summary.json'
assert not out.exists(), 'Do not overwrite a recorded summary.'
out.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'owned':inventory['owned_count'],
                  'theorems':inventory['theorem_count'],'axioms':summary['axiom_distribution'],
                  'pins':len(pins)}))
