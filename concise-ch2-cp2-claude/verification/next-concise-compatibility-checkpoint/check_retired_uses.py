from pathlib import Path
import hashlib, json
P = Path(__file__).resolve().parent
R = P.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
inputs = json.loads((P / 'inputs.json').read_text())
assert sha(P / 'main-preflight.json') == inputs['preflight_sha256']
rows = json.loads((P / 'main-preflight.json').read_text())
by = {r['name']: r for r in rows}
assert len(by) == len(rows) == 10898
owners = {r['name'] for r in rows if r['module'] == 'Concise.ConstructiveCompleteness'}
kept = {'Concise.ConstructiveCompleteness.' + n for n in [
    'infer_closed_of_values', 'children_from_derivations', 'traceSupported_derivation', 'traceSupported_complete']}
retired = owners - kept
assert len(owners) == 10 and len(retired) == 6 and kept <= owners
root = 'Concise.ConstructiveCompleteness.traceSupported_derivation'
assert all(n.startswith(root + '.') for n in retired)
allowed_incoming = retired | {root}
incoming = {n: [] for n in sorted(retired)}
external = []
for row in rows:
    for edge_kind in ['type_references', 'body_references']:
        for name in retired.intersection(row[edge_kind]):
            edge = {'name': row['name'], 'module': row['module'], 'edge_kind': edge_kind}
            incoming[name].append(edge)
            if row['name'] not in allowed_incoming:
                external.append({'target': name, **edge})
assert not external
assert all(incoming.values())
# Every direct local reference is represented, so absence is not produced by
# unresolved names in the exported project-local graph.
missing = sorted({n for row in rows for kind in ['type_references', 'body_references']
                  for n in row[kind]} - by.keys())
assert not missing
application_path = R / 'verification/work-calibration-bisector/application-result.json'
application = json.loads(application_path.read_text())
current = {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
assert current == application['source_sha256'] and len(current) == 111
assert current['Concise/ConstructiveCompleteness.lean'] == inputs['baseline_source_sha256']
result = {'status': 'passed-reference-retirement-check', 'scope': 'Pinned fresh main preflight project-local type/body graph, not an independent all-library axiom audit. All recorded local references resolve. Library imports precede these project declarations and do not reference them.',
    'preflight_sha256': sha(P / 'main-preflight.json'), 'preflight_report_sha256': sha(P / 'main-preflight-report.json'),
    'project_local_declarations': len(rows), 'project_local_modules': len({r['module'] for r in rows}),
    'missing_local_references': missing, 'retained_public_source_declarations': sorted(kept),
    'retired_generated_declarations': sorted(retired), 'all_incoming_edges': incoming,
    'outside_replaced_derivation_or_retired_auxiliaries': external,
    'main_source_cohort_count': len(current), 'main_source_cohort_sha256': current,
    'applied_source_cohort_record_sha256': sha(application_path),
    'no_main_change_or_promotion': True}
(P / 'retired-use.json').write_text(json.dumps(result, indent=2) + '\n')
print('Retired6: all incoming edges originate in the replaced derivation; no external references in10898 local declarations.')
