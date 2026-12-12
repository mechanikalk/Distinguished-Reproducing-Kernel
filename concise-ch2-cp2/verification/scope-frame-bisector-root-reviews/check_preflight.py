from pathlib import Path
import ast, hashlib, importlib.util, json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D = Path('/private/tmp/CH2BisectorFrameRoot')
p = R / 'scripts/check_concise.py'
spec = importlib.util.spec_from_file_location('main_audit', p)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
rows = json.loads((D/'main-preflight.json').read_text())
by = {x['name']: x for x in rows}
assert len(by) == len(rows)

def closure(root):
    seen, todo = set(), [root]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        assert n in by, n
        seen.add(n)
        todo.extend(by[n]['type_references'])
        todo.extend(by[n]['body_references'])
    return seen

def check(root, required, forbidden=(), body=()):
    required, forbidden, body = map(set, (required, forbidden, body))
    assert not (({root}|required|forbidden|body)-by.keys()), root
    reached = closure(root)
    assert required <= reached and not forbidden & reached and body <= set(by[root]['body_references']), (
        root, sorted(required-reached), sorted(forbidden & reached), sorted(body-set(by[root]['body_references'])))

certificate = m.certificate_route_audit(rows)
construction = m.geometric_construction_audit(rows)
tree = ast.parse(p.read_text())
numeric = next(x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == 'numeric_soundness_audit')
def assignment(fn, name):
    return next(x.value for x in fn.body if isinstance(x, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == name for t in x.targets))
specs = ast.literal_eval(assignment(numeric, 'specs'))
numeric_modules = ast.literal_eval(assignment(numeric, 'module_specs'))
for root, config in specs.items():
    check(root, config['required'], config['forbidden'], config['direct_body'])
for module, config in numeric_modules.items():
    owned = [x for x in rows if x['module'] == module]
    assert len(owned) == config['count']
    for row in owned:
        assert not set(config['forbidden']) & closure(row['name']), row['name']

structural = m.structural_solution_specs(by)
for root, config in structural.items():
    check(root, config['required'], config['forbidden_expanded'], config['direct_body'])
fn = next(x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == 'structural_solution_audit')
modules = ast.literal_eval(assignment(fn, 'expected_modules'))
for module, expected in modules.items():
    assert {x['name'] for x in rows if x['module'] == module} == expected.keys(), module

# These are the changed compatibility routes and the retained witness-body guard.
check('Concise.SolutionMembership.proofMember_checked', ['Concise.ConstructiveCodecs.checkTraceProofCode_eq'])
check('Concise.SolutionMembership.proofMember_reproduces', ['Concise.ConstructiveStoredFormula.reproductiveHolds_iff'])
check('Concise.SolutionMembership.supported_source_iff', ['Concise.ConstructiveEncoders.encodeTraceProof'],
      body=['Concise.ConstructiveEncoders.encodeTraceProof'])
radial = json.loads((R/'verification/radial-log-readouts-checkpoint/owned-axioms.json').read_text())
assert {x['name'] for x in rows if x['module'] == 'Concise.RadialLogReadouts'} == {x['name'] for x in radial}
domain_specs = m.domain_frame_specs(by)
for root, config in domain_specs.items():
    check(root, config['required'], config['forbidden_expanded'])
fn = next(x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == 'domain_frame_audit')
domain_modules = ast.literal_eval(assignment(fn, 'expected_modules'))
for module, expected in domain_modules.items():
    assert {x['name'] for x in rows if x['module'] == module} == expected.keys(), module
scope_specs = m.scope_frame_bisector_specs(by)
for root, config in scope_specs.items():
    check(root, config['required'], config['forbidden_expanded'])
fn = next(x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == 'scope_frame_bisector_audit')
scope_modules = ast.literal_eval(assignment(fn, 'expected_modules'))
for module, expected in scope_modules.items():
    assert {x['name'] for x in rows if x['module'] == module} == expected.keys(), module
scope_gates = ast.literal_eval(assignment(fn, 'scope_gates'))
scope_owned = 0
for module in ['Concise.ConstructiveScope', 'Concise.ConstructiveScopeBridge']:
    forbidden = set(scope_gates['all_owned_forbidden'])
    if module == 'Concise.ConstructiveScope':
        forbidden.update(scope_gates['core_additional_forbidden'])
    forbidden = {n for n in forbidden if n.startswith(('Concise.', 'Drk.'))}
    for name in scope_modules[module]:
        assert not forbidden & closure(name), name
        scope_owned += 1
assert scope_owned == 103
report = {'status': 'passed-reference-preflight-only',
          'certificate_routes': len(certificate), 'construction_routes': len(construction['routes']),
          'numeric_routes': len(specs), 'structural_routes': len(structural),
          'structural_module_name_counts': {mod: len(names) for mod,names in modules.items()},
          'radial_module_name_count': len(radial),
          'domain_frame_routes': len(domain_specs),
          'domain_frame_module_name_counts': {mod:len(names) for mod,names in domain_modules.items()},
          'checker_sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
          'scope_frame_bisector_routes': len(scope_specs),
          'scope_frame_bisector_module_name_counts': {mod:len(names) for mod,names in scope_modules.items()},
          'scope_owned_exclusions': scope_owned,
          'axiom_audit': False,
          'scope': 'Fresh compiled local type/body reference and ownership-name checks only. No axiom/kind results are manufactured or claimed; the full audit remains required.'}
(D/'main-preflight-report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
