"""Independent structural self-check plus preservation replay on the frozen140 graph."""
from pathlib import Path
import ast, hashlib, json
D = Path(__file__).resolve().parent
B = D.parent.parent / 'native-kernel-return-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
old = ast.parse((D / 'baseline/check_concise.py').read_text())
new = ast.parse((D / 'check_concise.unsealed.py').read_text())
def funcs(tree):
    return {n.name: ast.dump(n) for n in tree.body if isinstance(n, ast.FunctionDef)}
a, b = funcs(old), funcs(new)
assert b.keys() - a.keys() == {'native_kernel_return_specs', 'native_kernel_return_audit'}
assert not a.keys() - b.keys()
assert {name for name in a if a[name] != b[name]} == {'audit', 'geometric_construction_audit'}
def assignments(tree):
    return {n.targets[0].id: ast.dump(n) for n in tree.body
            if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
a, b = assignments(old), assignments(new)
assert all(a[name] == b[name] for name in a)
fo = ast.parse((D / 'baseline/check_foundation_core.py').read_text())
fn = ast.parse((D / 'check_foundation_core.py').read_text())
assert funcs(fo) == funcs(fn)
a, b = assignments(fo), assignments(fn)
assert {name for name in a if a[name] != b[name]} == {'MODULES'}
scope = {'__file__': str(D / 'check_concise.unsealed.py'), '__name__': 'native_template_review'}
exec(compile(new, str(D / 'check_concise.unsealed.py'), 'exec'), scope)
rejections = []
for name, call in [('specs', lambda: scope['native_kernel_return_specs']({})),
                   ('audit', lambda: scope['audit']({}, None)),
                   ('native_audit', lambda: scope['native_kernel_return_audit']([], {'routes': {}}, []))]:
    try:
        call()
    except scope['AuditError'] as error:
        rejections.append({'entry': name, 'error': str(error)})
    else:
        raise AssertionError('Unsealed entry accepted: ' + name)
baseline = read(B / 'manifest.json')
assert sha(B / 'verification/concise-audit.json') == baseline['main_report_sha256']
assert sha(B / 'verification/concise-dependencies-raw.json') == baseline['full_local_reference_graph']['sha256']
rows = read(B / 'verification/concise-dependencies-raw.json')
by = {row['name']: row for row in rows}; assert len(by) == len(rows)
cache = {}
def closure(root):
    if root not in cache:
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            reached.add(name)
            pending.extend(by[name]['type_references'])
            pending.extend(by[name]['body_references'])
        cache[root] = reached
    return cache[root]
replayed = []
for item in read(D / 'baseline-route-inventory.json')['rows']:
    root, record = item['root'], item['record']
    reached = closure(root)
    required, forbidden = set(record['required_present']), set(record['forbidden_absent'])
    direct = set(record.get('direct_body_present', [])) | set(record.get('direct_body_required_present', []))
    assert required <= reached and not forbidden & reached and direct <= set(by[root]['body_references']), item['path']
    assert set(record.get('diagnostic_suppliers_reached', [])) <= reached
    assert len(reached) == record['local_dependency_count']
    replayed.append({'path': item['path'], 'root': root, 'local_dependency_count': len(reached)})
assert len(replayed) == 930
oldreport = read(B / 'verification/concise-audit.json')
old_owned_gates = oldreport['native_datum_audit']['all_owned_routes']
assert len(old_owned_gates) == 327
for root, record in old_owned_gates.items():
    reached = closure(root)
    assert not set(record['forbidden_absent']) & reached, root
    assert set(record['diagnostic_suppliers_reached']) <= reached, root
    assert len(reached) == record['local_dependency_count'], root
    assert by[root]['module'] == record['module'] and by[root]['kind'] == record['kind']
    assert sorted(by[root]['axioms']) == record['axioms'] and by[root]['axioms_audited']
result = {'status':'passed-unsealed-template-self-check','main_applied':False,
 'checker_sha256':sha(D/'check_concise.unsealed.py'),'template_sha256':sha(D/'native-kernel-return-audit-template.pyfrag'),
 'generator_sha256':sha(D/'prepare_checker.py'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),
 'baseline_manifest_sha256':sha(B/'manifest.json'),'old_route_records_replayed':930,'old_routes':replayed,'old_native_datum_owner_gates_replayed':327,
 'old_function_changes_only':['audit','geometric_construction_audit'],'old_constants_unchanged_unsealed':True,
 'standalone_function_asts_unchanged':True,'unsealed_entries_rejected':rejections,
 'canonical_evidence_ready':False,'fresh_main_axiom_audit_claimed':False,
 'scope':'Static template/assembly self-check and exact930 route replay on frozen140 metadata. This is not independent peer approval, final155 preflight, canonical source sealing or a new main AX sweep.'}
(D/'template-self-check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='old_routes'},indent=2))
