"""Check the staged dependency delta without inventing fresh axiom evidence."""
from pathlib import Path
from collections import Counter
import ast, hashlib, json

D = Path(__file__).resolve().parent
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def load(path):
    scope={'__file__':str(path),'__name__':'private_checker_metadata_preflight'}
    exec(compile(path.read_text(),str(path),'exec'),scope)
    return scope
baseline=load(D/'baseline/check_concise.py')
candidate=load(D/'check_concise.lower-staged.py')
assert candidate['FINAL_SOURCE_COHORT'] is None
rows=read(D/'lower-local-references-raw.json')
assert all('axioms' not in row and 'axioms_audited' not in row for row in rows)
by={row['name']:row for row in rows}
contract=read(D/'lower-checker-contract.json')
assert contract['staged_checker_sha256']==sha(D/'check_concise.lower-staged.py')
replay=read(D/'lower-route-replay.json')
assert not replay['old_forbidden_conflicts'] and not replay['kind_conflicts']
certificate=candidate['certificate_route_audit'](rows)
geometry=candidate['geometric_construction_audit'](rows)
assert len(certificate)==122 and len(geometry['routes'])==245
old_specs=baseline['incidence_validity_specs'](by)
specs=candidate['incidence_validity_specs'](by)
assert len(old_specs)==39 and len(specs)==45
assert specs.keys()-old_specs.keys()==contract['new_lower_data_specs'].keys()
assert Counter(s['group'] for s in specs.values())=={'bridge':14,'actual_proof':5,'consumer':20,'lower_data':6}
old_six={'Concise.ProjectiveArithmetic.'+n+'_valid' for n in ['add','neg','sub','mul']}
old_six|={'Concise.ProjectiveReciprocal.reciprocal_valid','Concise.ProjectiveReciprocal.division_valid'}
wrappers=set(contract['power_data_wrappers_strengthened'])
for root, old in old_specs.items():
    new=specs[root]
    for key in ['required','direct_body','group','forbidden_prefixes']:
        assert old[key]==new[key],(root,key)
    expected=set(old['forbidden'])|(old_six if root in wrappers else set())
    assert set(new['forbidden'])==expected,root
expected_owned=contract['split_owned_contract']
owned={n:r for n,r in by.items() if r['module'] in {'Concise.IncidenceValidityBase','Concise.IncidenceValidity'}}
assert owned.keys()==expected_owned.keys()
for n,r in owned.items():
    assert r['kind']==expected_owned[n]['kind'] and r['module']==expected_owned[n]['module']
assert Counter(r['module'] for r in owned.values())=={'Concise.IncidenceValidityBase':11,'Concise.IncidenceValidity':5}
cache={}
def closure(root):
    if root not in cache:
        seen,pending=set(),[root]
        while pending:
            n=pending.pop()
            if n in seen:continue
            seen.add(n);pending.extend(by[n]['type_references']);pending.extend(by[n]['body_references'])
        cache[root]=seen
    return cache[root]
def check(root,required,forbidden,direct=()):
    reached=closure(root)
    assert set(required)<=reached,(root,'missing',sorted(set(required)-reached))
    assert not set(forbidden)&reached,(root,'forbidden',sorted(set(forbidden)&reached))
    assert set(direct)<=set(by[root]['body_references']),(root,'direct')
    return len(reached)
for root,spec in specs.items():
    check(root,spec['required'],spec['forbidden_expanded'],spec['direct_body'])
    if spec['group']=='lower_data':assert by[root]['kind']=='theorem'
    if spec['group']=='bridge':
        assert geometry['routes'][root]['required_present']==sorted(spec['required'])
        assert geometry['routes'][root]['forbidden_absent']==sorted(spec['forbidden_expanded'])

sets_changed=[]
for old in replay['all_rows']:
    root=old['root'];family=old['path'][0]
    required=set(old['old_required']);forbidden=set(old['old_forbidden'])
    direct=set(n for values in old['old_direct_body_fields'].values() for n in values)
    if family=='geometric_construction_audit':
        current=geometry['routes'][root]
        required=set(current['required_present']);forbidden=set(current['forbidden_absent'])
    elif family=='incidence_validity_audit':
        required=set(specs[root]['required']);forbidden=specs[root]['forbidden_expanded']
        direct=set(specs[root]['direct_body'])
    assert set(old['old_forbidden'])<=forbidden
    check(root,required,forbidden,direct)
    before_direct=set(n for values in old['old_direct_body_fields'].values() for n in values)
    assert direct==before_direct
    if required!=set(old['old_required']) or forbidden!=set(old['old_forbidden']):
        sets_changed.append({'path':old['path'],'root':root,
            'old_required':old['old_required'],'new_required':sorted(required),
            'removed_required':sorted(set(old['old_required'])-required),
            'added_required':sorted(required-set(old['old_required'])),
            'old_forbidden':old['old_forbidden'],'new_forbidden':sorted(forbidden),
            'removed_forbidden':sorted(set(old['old_forbidden'])-forbidden),
            'added_forbidden':sorted(forbidden-set(old['old_forbidden']))})
expected_paths={('geometric_construction_audit','routes','Concise.ProjectiveArithmetic.arithmetic_valid')}
expected_paths|={(family,'routes',root) for family in ['geometric_construction_audit','incidence_validity_audit'] for root in wrappers}
assert {tuple(r['path']) for r in sets_changed}==expected_paths
assert [r for r in sets_changed if r['removed_required']]==[
    next(r for r in sets_changed if r['root']=='Concise.ProjectiveArithmetic.arithmetic_valid')]
assert set(next(r for r in sets_changed if r['removed_required'])['removed_required'])=={
    'Concise.ProjectiveArithmetic.'+op+'_valid' for op in ['add','neg','sub','mul']}
assert all(not r['removed_forbidden'] for r in sets_changed)

# These tests exercise the real staged geometry guards, with no AX fiction.
negative=[]
for root in sorted(wrappers):
    altered=[dict(r,type_references=r['type_references']+['Concise.ProjectiveArithmetic.add_valid'])
             if r['name']==root else r for r in rows]
    try:candidate['geometric_construction_audit'](altered)
    except candidate['AuditError'] as error:
        assert 'forbidden=' in str(error) and 'Concise.ProjectiveArithmetic.add_valid' in str(error)
        negative.append({'case':root+' TYPE reintroduces old add_valid','rejected':True,'error':str(error)})
    else:raise AssertionError('Forbidden TYPE dependency accepted')
try:candidate['incidence_validity_audit'](rows,geometry,[])
except candidate['AuditError'] as error:
    assert 'not sealed' in str(error)
else:raise AssertionError('Unsealed full checker accepted')

# The only top-level AST change outside the three named functions is the unsealed cohort marker.
def unchanged_top(path):
    nodes=ast.parse(path.read_text()).body
    return [ast.dump(n) for n in nodes if not(isinstance(n,ast.FunctionDef) and n.name in contract['modified_functions'])
            and not(isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='FINAL_SOURCE_COHORT' for t in n.targets))]
assert unchanged_top(D/'baseline/check_concise.py')==unchanged_top(D/'check_concise.lower-staged.py')
result={'status':'passed-lower-dependency-preflight-final-cohort-unsealed','ready':False,
    'baseline_report_sha256':replay['baseline_report_sha256'],
    'fresh_lower_graph_sha256':sha(D/'lower-local-references-raw.json'),
    'staged_checker_sha256':sha(D/'check_concise.lower-staged.py'),
    'all608_old_dependency_route_records_replayed':True,'old_forbiddens_removed':[],
    'changed_old_gate_sets':sets_changed,'new_lower_data_gates':contract['new_lower_data_specs'],
    'existing_incidence_routes_preserved':39,'new_incidence_route_count':45,
    'exact_split_owned_metadata_checked':16,'new_base_owned':11,'facade_owned':5,
    'old_dependency_count_changes':replay['changed_dependency_counts'],
    'negative_metadata_cases':negative,'unsealed_checker_rejected':True,
    'other_top_level_asts_unchanged':True,
    'scope':'Metadata/dependency checks only. No current AX evidence was fabricated or inherited. Final119-source kernel cohort, canonical six-module owner/AX routes and complete graph still require binding before a final checker can be emitted.'}
(D/'lower-checker-preflight.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'old_routes_replayed':608,'changed_old_gate_sets':len(sets_changed),
    'old_count_changes':len(replay['changed_dependency_counts']),'new_lower_data_gates':6,
    'old_forbidden_removals':0,'fresh_AX_claims':False,'ready':False},indent=2))
