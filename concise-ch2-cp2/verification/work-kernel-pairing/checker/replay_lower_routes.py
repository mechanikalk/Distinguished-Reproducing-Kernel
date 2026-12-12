"""Replay every published dependency gate using fresh local metadata only.

No axiom fields are inserted into the fresh graph, and no prior AX query is
relabelled as a current query. Final pairing source/owner counts remain unset.
"""
from pathlib import Path
from collections import Counter, deque
import hashlib, json

D = Path(__file__).resolve().parent
R = D.parents[2]
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
inputs = read(D / 'lower-inputs.json')
assert read(D / 'lower-export-result.json')['returncode'] == 0
assert sha(D / 'baseline/concise-audit.json') == inputs['baseline_report_sha256']
assert sha(D / 'baseline/check_concise.py') == inputs['baseline_checker_sha256']
assert sha(D / 'baseline/local-references-raw.json') == inputs['baseline_graph_sha256']
rows = read(D / 'lower-local-references-raw.json')
baseline_rows = read(D / 'baseline/local-references-raw.json')
by = {r['name']: r for r in rows}
old = {r['name']: r for r in baseline_rows}
assert len(by) == len(rows) == len(old) == len(baseline_rows) == 10913
assert all('axioms' not in r and 'axioms_audited' not in r for r in rows)
missing_refs = sorted({n for row in rows for key in ['type_references', 'body_references']
                       for n in row[key]} - by.keys())
assert not missing_refs
private_old = '_private.Concise.IncidenceValidity.0.Concise.IncidenceValidity.cross_nonzero_inputs'
private_new = '_private.Concise.IncidenceValidityBase.0.Concise.IncidenceValidity.cross_nonzero_inputs'
rename = lambda n: private_new if n == private_old else n
assert old.keys()-by.keys() == {private_old}
assert by.keys()-old.keys() == {private_new}
preservation_dir = R / 'verification/work-construction-validity/next-lower-validity-review'
assert sha(preservation_dir / 'manifest.json') == inputs['preservation_manifest']['sha256']
preservation = read(preservation_dir / 'preservation.json')
contracts = read(preservation_dir / 'contracts.json')
assert preservation['status'] == 'passed'
expected_transfers = set(contracts['transferred_old_names'])
expected_bodies = set(contracts['allowed_changed_bodies'])
transfers, raw_body_ref_changes, mapped_body_ref_changes = [], [], []
for name, a in old.items():
    b = by[rename(name)]
    assert a['kind'] == b['kind'] and a['body_available'] == b['body_available'], name
    assert set(a['type_references']) == set(b['type_references']), name
    if a['module'] != b['module']:
        transfers.append(name)
        assert a['module'] == 'Concise.IncidenceValidity' and b['module'] == 'Concise.IncidenceValidityBase'
    if set(a['body_references']) != set(b['body_references']):
        raw_body_ref_changes.append(name)
    if {rename(n) for n in a['body_references']} != set(b['body_references']):
        mapped_body_ref_changes.append(name)
assert set(transfers) == expected_transfers
assert set(mapped_body_ref_changes) == expected_bodies
assert set(raw_body_ref_changes) == expected_bodies | {contracts['generic_helper_reference_change']}

cache = {}
def closure(root):
    if root in cache:
        return cache[root]
    seen, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        row = by[name]
        seen.add(name)
        pending.extend(row['type_references'])
        pending.extend(row['body_references'])
    cache[root] = seen
    return seen

def path_to(root, target):
    parent, pending = {root: None}, deque([root])
    while pending:
        name = pending.popleft()
        if name == target:
            path = []
            while name is not None:
                path.append(name)
                name = parent[name]
            return path[::-1]
        for dependency in by[name]['type_references'] + by[name]['body_references']:
            if dependency not in parent:
                parent[dependency] = name
                pending.append(dependency)
    return []

old_six = ['Concise.ProjectiveArithmetic.'+n+'_valid' for n in ['add','neg','sub','mul']]
old_six += ['Concise.ProjectiveReciprocal.reciprocal_valid', 'Concise.ProjectiveReciprocal.division_valid']
report = read(D / 'baseline/concise-audit.json')
replay = []
def walk(obj, path=()):
    if isinstance(obj, dict):
        if 'local_dependency_count' in obj and 'required_present' in obj and path and path[-1] in old:
            root = rename(path[-1])
            reached = closure(root)
            body_fields = {k: obj[k] for k in ['direct_body_present', 'direct_body_required_present'] if k in obj}
            direct = set(n for values in body_fields.values() for n in values)
            forbidden_found = sorted(set(obj.get('forbidden_absent', [])) & reached)
            replay.append({'path': list(path), 'root': root,
                'old_required': obj['required_present'], 'old_forbidden': obj.get('forbidden_absent', []),
                'old_direct_body_fields': body_fields,
                'missing_old_required': sorted(set(obj['required_present'])-reached),
                'present_old_forbidden': forbidden_found,
                'forbidden_paths': {n: path_to(root, n) for n in forbidden_found},
                'missing_old_direct_body': sorted(direct-set(by[root]['body_references'])),
                'kind_preserved': 'kind' not in obj or obj['kind'] == by[root]['kind'],
                'old_dependency_count': obj['local_dependency_count'], 'new_dependency_count': len(reached),
                'axiom_checks_performed': False})
        for key, value in obj.items():
            walk(value, path+(key,))
    elif isinstance(obj, list):
        for i, value in enumerate(obj):
            walk(value, path+(i,))
walk(report)
assert len(replay) == 608
wrappers = ['Concise.PowerCertificateSolution.checked_pointPower',
            'Concise.PowerCertificateSolution.power_member_data']
wrapper_rows = {name: {'old_six_validators_reached': sorted(set(old_six)&closure(name)),
    'new_generic_validity_path': path_to(name, 'Concise.IncidenceValidity.valid_of_nonzero'),
    'scope': 'Complete project-local type/body closure; fixed coefficient/scalar foundations remain. Full imported absence is separately established for these roots by the frozen19-route probe.'}
    for name in wrappers}
out = {'status': 'completed-fresh-metadata-route-replay',
    'all_current_route_records_replayed': len(replay),
    'route_families': dict(Counter(r['path'][0] for r in replay)),
    'local_graph_rows': len(rows), 'lower_only_concise_owned': sum(r['module']=='Concise' or r['module'].startswith('Concise.') for r in rows),
    'fresh_graph_sha256': sha(D / 'lower-local-references-raw.json'),
    'baseline_report_sha256': inputs['baseline_report_sha256'],
    'required_or_direct_body_changes': [r for r in replay if r['missing_old_required'] or r['missing_old_direct_body']],
    'old_forbidden_conflicts': [r for r in replay if r['present_old_forbidden']],
    'kind_conflicts': [r for r in replay if not r['kind_preserved']],
    'changed_dependency_counts': [r for r in replay if r['old_dependency_count'] != r['new_dependency_count']],
    'ownership_transfers': sorted(transfers), 'private_name_replacement': {private_old: private_new},
    'exact_mapped_old_body_reference_changes': sorted(mapped_body_ref_changes),
    'raw_old_body_reference_changes': sorted(raw_body_ref_changes),
    'private_body_scope': 'The private helper has unchanged local refs but a separately verified nonidentical full proof:11 norm/topology refs removed,0 added, same type and standard3 AX. Local-ref equality is not proof-body equality.',
    'compiled_preservation_manifest_sha256': inputs['preservation_manifest']['sha256'],
    'power_data_wrapper_strengthening_evidence': wrapper_rows,
    'all_rows': replay,
    'scope': 'Dependency/type/body-reference gates only. No fresh AX rows are fabricated, no full checker pass is claimed, and final pairing cohort source/owner counts remain unset.'}
(D / 'lower-route-replay.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['all_rows','changed_dependency_counts','required_or_direct_body_changes']},indent=2))
print('Required/direct changes:', json.dumps([{'path':r['path'],'missing_required':r['missing_old_required'],'missing_direct':r['missing_old_direct_body']} for r in out['required_or_direct_body_changes']],indent=2))
print('Changed dependency counts:',len(out['changed_dependency_counts']))
