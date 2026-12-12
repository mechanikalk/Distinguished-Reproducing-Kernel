"""Bind the strict native section Cauchy construction and its bounded owned inventory."""
from collections import Counter
import hashlib
import json
from pathlib import Path

P = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {'NativeSectionEnergy':'0003', 'NativeSectionCauchySequences':'0003',
            'NativeSectionCauchyQuotient':'0002','NativeSectionCauchyPositive':'0001',
            'NativeSectionCompletedAction':'0001','SectionCauchyAxioms':'0001'}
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
        bind(path, digest)
    cohort.append({'module':module, 'role':'inventory' if module=='SectionCauchyAxioms' else 'proof',
                   'source_sha256':result['source_sha256'], 'artifact_sha256':result['artifact_sha256'],
                   'build':str(base/'result.json'), 'build_sha256':bind(base/'result.json')})

inventory = json.loads((P/'owned-axioms.json').read_text())
assert inventory['status']=='passed'
expected = set(selected)-{'SectionCauchyAxioms'}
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
bind(P.parent/'build_core.py')
previous = P.parent.parent/'work-native-section-completion'
for name in ['checkpoint.json','sections/summary.json','cauchy-scalars/summary.json',
             'sections/reviews/foundation-status-independent-review.json']:
    bind(previous/name)
for name in ['NativeCauchyScalarUniformity.lean','NativeCauchyScalarUniformity.olean',
             'NativeCauchyScalarComplete.lean','NativeCauchyScalarComplete.olean']:
    bind(P.parent/'scalar-completeness'/name)
summary = {
    'status':'strict-builds-and-complete-owned-builtin-axiom-inventory-passed',
    'owned_count':inventory['owned_count'], 'theorem_count':inventory['theorem_count'],
    'module_counts':dict(sorted(Counter(r['module'] for r in inventory['rows']).items())),
    'axiom_distribution':dict(sorted(Counter(','.join(sorted(r['axioms'])) or '[]'
                                            for r in inventory['rows']).items())),
    'actual_import_count':len(inventory['actual_imports']), 'Mathlib_Drk_imports_absent':True,
    'cohort':cohort,
    'scope':[
        'Energy is the rational real part of the proved finite native noncompact section self-pairing. Triangle, scaling and continuity estimates are derived.',
        'The actual energy-Cauchy sequence quotient has a faithful embedding of finite sections; additive and completed-scalar actions are proved well-defined.',
        'Evaluation and pairing are actual Gaussian Cauchy-sequence classes. Hermitian/sesquilinear laws, coherent reproduction and literal native kernel values are preserved.',
        'Self-pairing is zero exactly for the zero section class. Evaluation and pairing converge in the independently constructed rational scalar uniform structure.',
        'Uniform completeness of the section quotient and injectivity of its evaluation on all classes have not been proved in this package.',
        'Actual points remain the Gaussian-rational ball. No full function-space identification, global complex geometry, primitive forcing, or native-code membership is claimed.',
        'All earlier checkpoint sources/artifacts are unchanged. This inventory owns exactly five new mathematical modules, including generated helpers.',
        'Constructed Gaussian arithmetic and measured Lean axioms remain. Bounded strict/builtin-axiom evidence does not claim a complete external artifact-forest audit.'
    ],
    'reviewed_files':dict(sorted(pins.items()))
}
out = P/'summary.json'
assert not out.exists(), 'Do not overwrite a recorded summary.'
out.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'owned':inventory['owned_count'],
                  'theorems':inventory['theorem_count'],'axioms':summary['axiom_distribution'],
                  'pins':len(pins)}))
