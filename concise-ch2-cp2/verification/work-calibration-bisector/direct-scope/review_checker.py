"""Independent exact-AST review of the proposed main checker; no main writes."""
from pathlib import Path
from collections import Counter
import ast, copy, hashlib, json
R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = R/'verification/work-calibration-bisector'
D = Q/'direct-scope'
B = R/'verification/calibration-bisector-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
dump = lambda x: ast.dump(x, include_attributes=False)
def assignment(fn, name):
    return next(n for n in fn.body if isinstance(n, ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))
def functions(tree):
    return {n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
pins=read(Q/'checker-inputs.json')
assert pins['ready'] is True
assert sha(Q/'checker-inputs.json')=='1d50eac4722c553a167f032f9f8cf602db7d4a933b131e16162be06a5fd7031e'
assert sha(Q/'check_concise.py')=='78567c95c40cf303a1317a4c0a2a8ade4ebf2cb8abc8f1a5ad4fc3bdd5f7085d'
assert sha(B/'scripts/check_concise.py')==pins['baseline_checker_sha256']
for path,h in pins['files'].items(): assert sha(Path(path))==h,path
old=ast.parse((B/'scripts/check_concise.py').read_text())
new=ast.parse((Q/'check_concise.py').read_text())
fo,fn=functions(old),functions(new)
added={'calibration_bisector_specs','calibration_bisector_audit'}
changed={'structural_solution_specs','geometric_construction_audit','audit'}
assert fn.keys()-fo.keys()==added and not fo.keys()-fn.keys()
assert {n for n in fo if dump(fo[n])!=dump(fn[n])}==changed
# Restore exactly one approved dictionary entry and compare the whole function.
a=ast.literal_eval(assignment(fo['structural_solution_specs'],'specs').value)
b=ast.literal_eval(assignment(fn['structural_solution_specs'],'specs').value)
gate=pins['replacement_gate'];root=gate['root']
assert set(a)==set(b) and len(a)==17
assert {k for k in a if a[k]!=b[k]}=={root}
assert a[root]==gate['before'] and b[root]==gate['after']
frozen=read(R/'verification/constructive-completeness-scope-route-checkpoint/checker-gate-delta.json')
assert gate['before']==frozen['before'] and gate['after']==frozen['after']
assert set(a[root]['forbidden'])<=set(b[root]['forbidden'])
assert set(a[root]['required'])<=set(b[root]['forbidden'])
assert b[root]['direct_body']==['Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs']
restore=copy.deepcopy(fn['structural_solution_specs'])
assignment(restore,'specs').value=copy.deepcopy(assignment(fo['structural_solution_specs'],'specs').value)
assert dump(restore)==dump(fo['structural_solution_specs'])
# Construction gains exactly one dispatch loop, never substitutes old routes.
restore=copy.deepcopy(fn['geometric_construction_audit'])
newloops=[n for n in restore.body if isinstance(n,ast.For) and any(isinstance(x,ast.Name) and x.id=='calibration_bisector_specs' for x in ast.walk(n))]
assert len(newloops)==1
restore.body.remove(newloops[0]);assert dump(restore)==dump(fo['geometric_construction_audit'])
# Audit gains only stale-output unlink and the new contract invocation.
restore=copy.deepcopy(fn['audit'])
remove=[]
for n in restore.body:
    if isinstance(n,ast.Expr) and any(isinstance(x,ast.Constant) and x.value=='concise-completeness-type-axioms.json' for x in ast.walk(n)):remove.append(n)
    elif isinstance(n,ast.Assign) and any(isinstance(x,ast.Constant) and x.value=='calibration_bisector_audit' for target in n.targets for x in ast.walk(target)):remove.append(n)
assert len(remove)==2
for n in remove:restore.body.remove(n)
assert dump(restore)==dump(fo['audit'])
restored=copy.deepcopy(new)
restored.body=[copy.deepcopy(fo[n.name]) if isinstance(n,ast.FunctionDef) and n.name in changed else n for n in restored.body if not(isinstance(n,ast.FunctionDef) and n.name in added)]
assert dump(restored)==dump(old)
# Independent frozen-file reconstruction of the exact new contracts/routes.
owned={};specs={}
for package in pins['packages']:
    contract=read(Path(package['owned_contract']));assert not set(owned)&set(contract);owned.update(contract)
    for entry in read(Path(package['routes'])):
        endpoint=entry['root'];assert endpoint not in specs
        specs[endpoint]={'group':entry.get('group',package['group']),**{k:sorted(n for n in entry.get(k,[]) if n.startswith(('Concise.','Drk.'))) for k in ['required','forbidden','direct_body']},**{k:entry.get(k,[]) for k in ['forbidden_prefixes','forbidden_name_fragments']}}
consumers=read(R/'verification/constructive-scope-completeness-supplement/consumer-routes.json')
assert pins['consumer_routes']==consumers
for row in consumers:
    assert row['root'] not in specs;specs[row['root']]={k:v for k,v in row.items() if k!='root'}
assert len(owned)==5 and sum(map(len,owned.values()))==152
assert {k:len(v) for k,v in owned.items()}==pins['expected_owned_counts']
assert ast.literal_eval(assignment(fn['calibration_bisector_audit'],'expected_modules').value)==owned
assert ast.literal_eval(assignment(fn['calibration_bisector_specs'],'specs').value)==specs
assert dict(Counter(s['group'] for s in specs.values()))==pins['route_counts'] and len(specs)==28
scope=read(Path(pins['scope_gates']))
assert ast.literal_eval(assignment(fn['calibration_bisector_audit'],'scope_gates').value)==scope
baseline_rows=read(B/'verification/concise-dependencies-raw.json')
bridge={x['name'] for x in baseline_rows if x['module']=='Concise.ConstructiveScopeBridge'}
assert len(bridge)==68 and bridge<=set(scope['forbidden_local'])
assert set(owned['Concise.ConstructiveScopeLegacy'])<=set(scope['forbidden_local'])
assert len(owned['Concise.ConstructiveScopeCompleteness'])==93
assert not set(owned['Concise.ConstructiveScopeCompleteness'])&set(scope['forbidden_local'])
assert ast.literal_eval(assignment(fn['calibration_bisector_audit'],'expected_types').value)=={'Concise.ConstructiveScope.complete':[],'Concise.ConstructiveCompleteness.traceSupported_complete':['Classical.choice','Quot.sound','propext']}
# The generated new functions are exactly the independently read template filled with frozen data.
prep=ast.parse((Q/'prepare_checker.py').read_text())
template=ast.literal_eval(next(n.value for n in prep.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='TEMPLATE' for t in n.targets)))
import pprint
for marker,value in [('SPECS',specs),('OWNED',owned),('GATES',scope),('COUNTS',pins['route_counts'])]:template=template.replace('@@'+marker+'@@',pprint.pformat(value,sort_dicts=True,width=105))
expected_functions=functions(ast.parse(template))
assert all(dump(fn[k])==dump(expected_functions[k]) for k in added)
# Exactly the independently probed statement-only addition; original exporter code otherwise identical.
export=(Q/'ExportConciseDependencies.lean').read_text();a=export.index('  -- Audit statement types separately');b=export.index('  -- Preserve the independent built-in audit',a)
assert export[:a]+export[b:]==(B/'scripts/verification/ExportConciseDependencies.lean').read_text()
assert sha(Q/'ExportConciseDependencies.lean')=='8a0d4329c17624951504c0181df5a7d4692db1dfe8b1dd7885110e29c4d16648'
probe=read(D/'exporter-static-review.json');assert probe['status']=='static-review-and-private-type-probe-passed' and probe['reviewed_exporter_sha256']==sha(Q/'ExportConciseDependencies.lean')
result={'status':'passed','reviewed_checker_sha256':sha(Q/'check_concise.py'),'reviewed_exporter_sha256':sha(Q/'ExportConciseDependencies.lean'),'checker_inputs_sha256':sha(Q/'checker-inputs.json'),'review_script_sha256':sha(Path(__file__)),'scope':'Independent static full-AST delta and immutable-contract review. No main execution or fabricated axiom values. Existing functions unchanged except one exact stronger completeness gate,21construction additions and new audit invocation/output freshness. Two statement-only AX queries are independently compiled/probed; actual fresh main audit remains required.','new_owned_declarations':152,'new_routes':28,'route_counts':pins['route_counts'],'direct_owned_exclusions':93,'old_structural_routes':17,'changed_existing_gate':root,'removed_old_forbidden_checks':[],'all_other_existing_contracts_unchanged':True,'exporter_existing_code_unchanged':True,'statement_type_probe_passed':True}
(D/'checker-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':'passed','review_sha256':sha(D/'checker-review.json'),'checker_sha256':result['reviewed_checker_sha256']}))
