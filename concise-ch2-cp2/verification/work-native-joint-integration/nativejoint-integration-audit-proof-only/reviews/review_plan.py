"""Independent static review of the explicitly revised olean-only audit contract."""
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, json, re
A = Path(__file__).resolve().parents[1]
I = A.parent
R = I.parents[1]
V3 = I / 'nativejoint-integration-audit-direct'
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
def rehash(files):
    for p,h in files.items():
        assert sha(p) == h, p

checks = read(A / 'preparation-checks.json')
assert len(checks['files']) == 13 and not checks['lean_or_probe_execution']
rehash(checks['files'])
for name in ('v2-origin.json', 'v3-origin.json'):
    origin = read(A / name)
    rehash(origin['files'])
    assert sha(origin['review']) == origin['review_sha256']
origin = read(A / 'v3-origin.json')
assert origin['review_sha256'] == 'bbf9517b8e43e524ad1bdb9da1f574f58c80a466399d4bc742120b1137ae5bcf'
prior = read(origin['review'])
assert prior['status'] == 'independent-audit-plan-review-passed' and prior['unresolved'] == []
rehash(prior['reviewed_files'])
for name in ('Audit.lean', 'Probe.lean', 'provenance-catalog.json'):
    assert sha(A / name) == sha(V3 / name)
for name in ('prepare.py', 'common.py', 'receipt_direct.py', 'run.py', 'verify.py'):
    ast.parse((A / name).read_text())
plan, old = read(A / 'plan.json'), read(V3 / 'plan.json')
for key in ('owned_modules', 'owned_module_count', 'application_plan', 'application_plan_sha256', 'source_manifest', 'source_manifest_sha256', 'target_root', 'project_artifact_root', 'installation_receipt', 'fresh_candidate_gate', 'compiler', 'compiler_sha256', 'raw_project_modules', 'raw_umbrella', 'full_umbrella', 'allowed_axioms', 'collector_timeout_seconds', 'probe_timeout_seconds'):
    assert plan[key] == old[key], key
assert plan['build_mode'] == 'direct-lean-olean-only'
assert plan['full_lake_build_success'] is False and plan['native_c_requested'] is False and plan['editor_info_requested'] is False
assert plan['main_build_receipt'] == str(I / 'main-application/main-proof-build-no-ilean/result.json')
assert sha(plan['direct_build_plan']) == plan['direct_build_plan_sha256']
assert sha(plan['direct_build_runner']) == plan['direct_build_runner_sha256']
preparation = read(A / 'preparation-inputs.json')
rehash(preparation['files'])
fallback = read(plan['direct_build_plan'])
assert fallback['contract'] == 'direct-lean-olean-only-v2'
assert len(fallback['owned_modules']) == 121 and len(fallback['baseline_modules']) == 109
assert {r['module'] for r in fallback['owned_modules']} == set(plan['owned_modules'])
assert fallback['owned_modules'] == read(old['direct_build_plan'])['owned_modules']
assert fallback['baseline_modules'] == read(old['direct_build_plan'])['baseline_modules']

for name in ('run.py', 'verify.py'):
    expected = (V3 / name).read_text().replace('direct-lean-no-c', 'direct-lean-olean-only').replace("'native_c_requested':False,", "'native_c_requested':False,'editor_info_requested':False,")
    assert (A / name).read_text() == expected, name
common = (A / 'common.py').read_text()
expected = (V3 / 'common.py').read_text().replace('direct-lean-no-c', 'direct-lean-olean-only').replace(
    " origin=read(A/'v2-origin.json');rehash(origin['files']);assert sha(origin['review'])==origin['review_sha256']",
    " for origin_name in ['v2-origin.json','v3-origin.json']:\n  origin=read(A/origin_name);rehash(origin['files']);assert sha(origin['review'])==origin['review_sha256']")
assert common == expected
receipt = (A / 'receipt_direct.py').read_text()
builder = Path(plan['direct_build_runner']).read_text()
assert "'-i'" not in receipt and "'-i'" not in builder
assert "assert fresh_locations[0]['exists']" in receipt and "fresh_locations[3]['exists']" not in receipt
for snippet in ("assert build['editor_info_requested'] is False", "assert result['editor_info_requested'] is False", "assert adoption['owned_direct_execution_stopped'] and adoption['no_owned_direct_compiler_children']", "prior_direct['status'] == 'failed'", "assert len(archive) == 726", "assert len(stages) == 121", "assert stage_inputs['project_input_locations'] == base_locations + published", "assert fresh_locations == cohort(name,stage/'fresh-output')", "assert published_locations == cohort(name,main)", "assert a['exists'] == b['exists'] and a.get('sha256') == b.get('sha256')"):
    assert snippet in receipt, snippet
assert "require(fresh[0]['exists'], f'Missing fresh primary: {name}')" in builder
assert "require(published_row['exists'] == loc['exists'] and published_row.get('sha256') == loc.get('sha256')" in builder

manifest = read(plan['source_manifest'])
sources = {r['module']:r['source_sha256'] for r in read(plan['application_plan'])['install_sources']}
owned = set(plan['owned_modules'])
seen, todo, external = set(), ['NativeJointRaw'], set()
while todo:
    name = todo.pop()
    if name in seen:
        continue
    seen.add(name)
    p = R / 'Joint' / (name + '.lean') if name in owned else R / Path(*name.split('.')).with_suffix('.lean')
    assert p.resolve() == p
    assert sha(p) == (sources[name] if name in owned else manifest['modules'][name]['source_sha256'])
    for line in p.read_text().splitlines():
        match = re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$', line)
        if match:
            for dep in match[1].split('--',1)[0].split():
                if dep in owned or dep in manifest['modules']:
                    todo.append(dep)
                else:
                    external.add(dep)
assert seen == set(plan['raw_project_modules']) and len(seen) == 99 and external == {'Init'}
catalog = read(A / 'provenance-catalog.json')
assert len(catalog['packages']) == 12 and len({p['manifest'] for p in catalog['packages']}) == 11
reviewed = dict(checks['files'])
for p in (A / 'preparation-checks.json', Path(origin['review']), Path(plan['direct_build_plan']), Path(plan['direct_build_runner']), Path(__file__), L / 'src/lean/Lean/Elab/Frontend.lean', L / 'src/lean/Lean/Environment.lean'):
    reviewed[str(p)] = sha(p)
report = {
    'status': 'independent-audit-plan-review-passed', 'reviewer': 'foundation_status', 'unresolved': [],
    'time_utc': datetime.now(timezone.utc).isoformat(), 'reviewed_files': reviewed,
    'contract': 'Strict direct Lean -o-only proofs; optional sidecars must exactly match fresh emitted or absent states.',
    'checks': {'stable_preparation_files': 13, 'Python_sources_parsed': 5, 'preparation_pins_rehashed': len(preparation['files']), 'owned_modules': 121, 'baseline_modules': 109, 'raw_installed_source_files_retraversed': 99, 'raw_external_direct_imports': ['Init'], 'frozen_audit_baselines': 12, 'frozen_packages': 11, 'Lean_probe_or_collector_executed_by_review': False},
    'findings': [
        'The mathematical source cohort, topological source/dependency rows, complete Lean collectors and frozen provenance catalog are unchanged.',
        'The runner and graph/axiom verifier differ from reviewed v3 only in explicit build-mode and no-editor-metadata reporting. Import, ownership, union-graph, axiom and frozen-provenance gates are unchanged.',
        'Concrete fallback-v2 helper and receipt validator both require all 121 fresh successful -o-only compiler commands, exact source snapshots, fresh primary artifacts and exact four optional sidecar locations; no stale sidecar substitution is permitted.',
        'Failed full-Lake and failed -o/-i receipts, stopped-owned-process adoption, prior archive, all 109 baseline dependencies, all current input files and publication/trace absence conditions remain mandatory.',
        'Pinned Lean frontend writes olean independently of optional ilean IDE-reference generation; writeModule automatically emits module-system olean parts and IR when appropriate. Omitting -i does not skip the kernel proof elaboration required for the successful -o artifact.',
        'Both earlier audit contracts and reviews remain preserved and rehash-bound, without granting execution authority to this new contract.',
    ],
    'scope_limits': [
        'This is a plan/gate review. Actual root adoption, terminal fresh build success, collector success and exact frozen provenance equality remain execution prerequisites or later verification obligations.',
        'No successful full NativeJoint Lake/native-C build or IDE metadata build is claimed; the two unsuccessful attempts remain distinct evidence.',
        'The initial 121-module library does not include later halving/incidence packages and does not replace the existing Concise166 audit.',
        'ComplexInterpretation, original admission, historical source theorem suppliers and measured Lean axioms remain; no primitive foundational closure or whole-datum uniqueness is claimed.',
    ],
    'source_or_artifact_changes': False,
}
out = A / 'reviews/foundation-status-plan-review.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'path': str(out), 'sha256': sha(out), 'plan_sha256': sha(A / 'plan.json'), 'checks': report['checks']}))
