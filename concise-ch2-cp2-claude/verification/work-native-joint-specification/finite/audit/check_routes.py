from pathlib import Path
from collections import Counter
import hashlib, json, re
D = Path(__file__).resolve().parent
F = D.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
write = lambda n, x: (D / n).write_text(json.dumps(x, indent=2) + '\n')
run = read(D / 'result.json')
assert run['status'] == 'passed' and run['exit_code'] == 0
assert all(run[n] for n in ['bound_files_unchanged', 'original_sources_artifacts_unchanged',
                            'all_imported_primary_artifacts_bound'])
assert run['inputs_sha256'] == sha(D / 'inputs.json') and run['mathlib_or_drk_modules'] == []
raw = read(D / 'full-graph.json')
graph = {r['name']: r for r in raw}
owned = read(D / 'owned-axioms.json')['rows']
names = {r['name'] for r in owned}
assert len(graph) == len(raw) == 804 and len(names) == len(owned) == 68
assert names == set(read(D / 'compiled-inventory.json'))
assert all(r['kind'] != 'missing' for r in raw)
edges = {n: set(r['dependencies']) | set(r['type_references']) | set(r['body_references'])
         for n, r in graph.items()}
assert all(ds <= graph.keys() for ds in edges.values())
assert not any(r['module'].startswith(('Mathlib', 'Drk')) for r in raw)
forbidden = {'NativeJointSentence', 'NativeJointBooleanCountermodel',
             'NativeJointScalarReflectionCore', 'NativeJointScalarReflectionSemantics',
             'NativeJointCombinedCore', 'NativeJointComplexRules',
             'NativeJointCompanionCertificate', 'NativeJointAdjointCertificate'}
axioms = {n for n, r in graph.items() if r['kind'] == 'axiom'}
assert axioms <= {'propext', 'Quot.sound'}
closures, gates = {}, {}
for r in owned:
    seen, todo = set(), [r['name']]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(edges[n])
    measured = axioms & seen
    assert measured == set(r['builtin_axioms']) == set(r['memoized_axioms']) and r['equal']
    assert not {'sorryAx', 'Classical.choice'} & seen
    assert not any(graph[n]['module'] in forbidden for n in seen)
    closures[r['name']] = seen
    gates[r['name']] = {'module': r['module'], 'kind': r['kind'],
                        'axioms': sorted(measured), 'full_dependency_count': len(seen),
                        'no_target_scalar_or_geometry_suppliers': True}
N = 'Concise.NativeJoint'
R, I, X = N + 'FiniteRules.', N + 'FiniteInference.', N + 'Extensible.'
specs = {}
def route(name, required=(), direct=(), empty=False):
    specs[name] = {'required': list(required), 'direct_body': list(direct),
                   'empty_axioms_required': empty}
route(R + 'mapSubstitution_sound', [N + 'Substitution.substTerm_sound'],
      [N + 'Substitution.substTerm_sound'])
route(R + 'sumCongruence_sound', [N + 'Substitution.congrArgTwo'],
      [N + 'Substitution.congrArgTwo'], True)
route(R + 'sumMap_sound', [R + 'mapSubstitution_sound', N + 'Substitution.congrArgTwo'],
      [R + 'mapSubstitution_sound', N + 'Substitution.congrArgTwo'])
route(I + 'elaborateRule', [N + 'Elaboration.elaborate', N + 'Elaboration.expect'], empty=True)
route(I + 'inferRule', [I + 'elaborateRule', I + 'conclusion'],
      [I + 'elaborateRule', I + 'conclusion'], True)
route(I + 'conclusion_sound', [R + 'sumCongruence_sound', R + 'sumMap_sound'],
      [R + 'sumCongruence_sound', R + 'sumMap_sound'])
route(I + 'inferRule_sound', [I + 'conclusion_sound', I + 'elaborateRule'],
      [I + 'conclusion_sound'])
route(I + 'checked_sound', [X + 'check_sound', I + 'inferRule_sound'],
      [X + 'check_sound', I + 'inferRule_sound'])
for name in re.findall(r'^theorem (\w+)', (F / 'NativeJointFiniteChecks.lean').read_text(), re.M):
    route(N + 'FiniteChecks.' + name, [X + 'check'], empty=True)
routes = {}
for name, spec in specs.items():
    assert name in names and set(spec['required']) <= closures[name], (name, spec)
    assert set(spec['direct_body']) <= set(graph[name]['body_references']), name
    if spec['empty_axioms_required']:
        assert not gates[name]['axioms'], name
    routes[name] = {**spec, **gates[name]}
summary = {'status': 'passed', 'source_cohort_sha256': sha(F / 'source-cohort.json'),
    'audit_result_sha256': sha(D / 'result.json'), 'owned_count': len(owned),
    'owned_theorems': sum(r['kind'] == 'theorem' for r in owned), 'modules': 3,
    'full_graph_nodes': len(graph), 'all_owned_routes': len(gates), 'selected_routes': len(routes),
    'axiom_distribution': dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in owned)),
    'kernel_tests': 12, 'mathlib_drk_choice_absent': True,
    'scope': 'Generic finite-sum congruence retains its universal equality premise; sum-map fusion is capture-safe. Both hold for arbitrary ScalarOps and arbitrary or empty Index. No scalar algebra or datum theorem is an inference rule.',
    'joint_certificate_constructed': False, 'foundations_eliminated': False,
    'expression_evidence': 'Structural fingerprints only; no raw body preservation claim.'}
write('route-specs.json', specs)
write('all-owned-route-gates.json', gates)
write('routes.json', routes)
write('summary.json', summary)
print(json.dumps(summary, indent=2))
