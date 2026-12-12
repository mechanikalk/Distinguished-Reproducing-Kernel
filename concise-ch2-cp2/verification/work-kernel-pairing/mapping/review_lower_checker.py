"""Independent bounded lower-checker review; writes only this private result."""
from pathlib import Path
from collections import Counter
import ast, hashlib, json

D = Path(__file__).resolve().parent
R = D.parents[2]
K = D.parent / 'checker'
B = R / 'verification/kernel-pairing-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
before = sha(R / 'verification/concise-audit.json')
paths = ['prepare_lower_checker.py', 'check_concise.lower-staged.py',
         'preflight_lower_checker.py', 'lower-checker-contract.json',
         'lower-checker-preflight.json', 'lower-local-references-raw.json',
         'lower-route-replay.json', 'lower-inputs.json', 'baseline/check_concise.py']
pins = {p: sha(K / p) for p in paths}
assert pins['baseline/check_concise.py'] == sha(B / 'scripts/check_concise.py')
contract = read(K / 'lower-checker-contract.json')
assert not contract['ready'] and contract['final_source_cohort'] is None
assert contract['staged_checker_sha256'] == pins['check_concise.lower-staged.py']
allowed = {'geometric_construction_audit', 'incidence_validity_specs', 'incidence_validity_audit'}
assert set(contract['modified_functions']) == allowed
def remaining(path):
    return [ast.dump(n) for n in ast.parse(path.read_text()).body
            if not (isinstance(n, ast.FunctionDef) and n.name in allowed)
            and not (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name)
                     and t.id == 'FINAL_SOURCE_COHORT' for t in n.targets))]
assert remaining(K / 'baseline/check_concise.py') == remaining(K / 'check_concise.lower-staged.py')
def load(path):
    scope = {'__name__': 'independent_metadata_review', '__file__': str(path)}
    exec(compile(path.read_text(), str(path), 'exec'), scope)
    return scope
old = load(K / 'baseline/check_concise.py')
new = load(K / 'check_concise.lower-staged.py')
assert new['FINAL_SOURCE_COHORT'] is None
rows = read(K / 'lower-local-references-raw.json')
assert len(rows) == 10913 and all('axioms' not in r and 'axioms_audited' not in r for r in rows)
by = {r['name']: r for r in rows}
assert len(by) == len(rows)
geometry = new['geometric_construction_audit'](rows)['routes']
assert len(geometry) == 245 and len(new['certificate_route_audit'](rows)) == 122
specs, old_specs = new['incidence_validity_specs'](by), old['incidence_validity_specs'](by)
assert len(specs) == 45 and len(old_specs) == 39
assert specs.keys() - old_specs.keys() == contract['new_lower_data_specs'].keys()
six = {'Concise.ProjectiveArithmetic.'+n+'_valid' for n in ['add','neg','sub','mul']}
six |= {'Concise.ProjectiveReciprocal.reciprocal_valid','Concise.ProjectiveReciprocal.division_valid'}
wrappers = set(contract['power_data_wrappers_strengthened'])
for name, config in old_specs.items():
    for key in ['required','direct_body','forbidden_prefixes','group']:
        assert config[key] == specs[name][key], (name,key)
    assert set(specs[name]['forbidden']) == set(config['forbidden']) | (six if name in wrappers else set())
cache = {}
def reached(root):
    if root not in cache:
        seen, pending = set(), [root]
        while pending:
            n = pending.pop()
            if n in seen: continue
            seen.add(n)
            pending.extend(by[n]['type_references'] + by[n]['body_references'])
        cache[root] = seen
    return cache[root]
frozen = read(B / 'verification/concise-audit.json')
inventory = read(D / 'baseline112-route-inventory.json')
assert inventory['route_records'] == len(inventory['rows']) == 608
changed = []
for row in inventory['rows']:
    old_row = frozen
    for key in row['path']: old_row = old_row[key]
    assert old_row['required_present'] == row['required_present']
    required, forbidden = set(row['required_present']), set(row['forbidden_absent'])
    direct = {n for k,v in old_row.items() if k.startswith('direct_body') and isinstance(v,list) for n in v}
    root = row['root']
    if row['path'][0] == 'geometric_construction_audit':
        required, forbidden = set(geometry[root]['required_present']), set(geometry[root]['forbidden_absent'])
    elif row['path'][0] == 'incidence_validity_audit':
        required, forbidden = set(specs[root]['required']), specs[root]['forbidden_expanded']
        assert direct == set(specs[root]['direct_body'])
    assert set(row['forbidden_absent']) <= forbidden
    assert required <= reached(root) and not forbidden & reached(root)
    assert direct <= set(by[root]['body_references'])
    if required != set(row['required_present']) or forbidden != set(row['forbidden_absent']):
        changed.append(row['path'])
expected = {('geometric_construction_audit','routes','Concise.ProjectiveArithmetic.arithmetic_valid')}
expected |= {(family,'routes',n) for n in wrappers
             for family in ['geometric_construction_audit','incidence_validity_audit']}
assert set(map(tuple,changed)) == expected
for n, config in contract['new_lower_data_specs'].items():
    assert by[n]['kind'] == 'theorem'
    assert set(config['required']) <= reached(n)
    assert set(config['direct_body']) <= set(by[n]['body_references'])
    assert not specs[n]['forbidden_expanded'] & reached(n)
owned = {n:r for n,r in by.items() if r['module'] in {'Concise.IncidenceValidityBase','Concise.IncidenceValidity'}}
assert owned.keys() == contract['split_owned_contract'].keys()
assert Counter(r['module'] for r in owned.values()) == {'Concise.IncidenceValidityBase':11,'Concise.IncidenceValidity':5}
for n,r in owned.items():
    assert (r['module'],r['kind']) == (contract['split_owned_contract'][n]['module'],contract['split_owned_contract'][n]['kind'])
try:
    new['incidence_validity_audit'](rows, {'routes':geometry}, [])
except new['AuditError'] as e:
    assert 'not sealed' in str(e)
else:
    raise AssertionError('Unsealed full audit accepted')
assert pins == {p: sha(K / p) for p in paths}
assert sha(R / 'verification/concise-audit.json') == before
out = {'status':'passed', 'unresolved':[], 'reviewed_files':pins,
       'independent_helper_sha256':sha(Path(__file__)),
       'three_function_ast_boundary_passed':True,
       'all608_baseline_routes_independently_replayed':True,
       'old_changed_gate_paths':changed, 'old_forbidden_removals':0,
       'new_lower_data_routes':6, 'split_owned_metadata':{'base':11,'facade':5},
       'unsealed_full_checker_rejected':True, 'main_report_unchanged':before,
       'scope':'Static code/scope review plus independent metadata-only graph execution. No AX data was fabricated; no full main or final119 audit was executed. Final canonical119 graph/AX contracts and independently reviewed sealing remain required.'}
(D / 'lower-checker-independent-review.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':'passed','review_sha256':sha(D/'lower-checker-independent-review.json')},indent=2))
