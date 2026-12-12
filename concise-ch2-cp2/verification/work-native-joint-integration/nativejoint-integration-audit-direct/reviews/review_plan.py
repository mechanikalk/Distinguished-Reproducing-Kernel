"""Independent static review replay for the distinct direct-proof audit contract."""
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, json, re

A = Path(__file__).resolve().parents[1]
I = A.parent
R = I.parents[1]
V2 = I / 'nativejoint-integration-audit'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
def rehash(files):
    for path, expected in files.items():
        assert sha(path) == expected, path

checks = read(A / 'preparation-checks.json')
rehash(checks['files'])
assert len(checks['files']) == 12 and not checks['lean_or_probe_execution']
origin = read(A / 'v2-origin.json')
rehash(origin['files'])
assert sha(origin['review']) == origin['review_sha256'] == '106bc80fe103ec901304958325316d0cfcf7cb241404aeb9d7aaa68bcdcf3619'
previous = read(origin['review'])
rehash(previous['reviewed_files'])
assert previous['status'] == 'independent-audit-plan-review-passed' and not previous['unresolved']
for n in ('Audit.lean', 'Probe.lean', 'provenance-catalog.json'):
    assert sha(A / n) == sha(V2 / n), n
for n in ('prepare.py', 'common.py', 'receipt_direct.py', 'run.py', 'verify.py'):
    ast.parse((A / n).read_text(), filename=str(A / n))
plan = read(A / 'plan.json')
old = read(V2 / 'plan.json')
for key in ('owned_modules', 'owned_module_count', 'application_plan', 'application_plan_sha256', 'source_manifest', 'source_manifest_sha256', 'target_root', 'project_artifact_root', 'installation_receipt', 'fresh_candidate_gate', 'compiler', 'compiler_sha256', 'raw_project_modules', 'raw_umbrella', 'full_umbrella', 'allowed_axioms', 'collector_timeout_seconds', 'probe_timeout_seconds'):
    assert plan[key] == old[key], key
assert plan['build_mode'] == 'direct-lean-no-c' and plan['full_lake_build_success'] is False and plan['native_c_requested'] is False
assert plan['main_build_receipt'] == str(I / 'main-application/main-proof-build/result.json')
assert sha(plan['direct_build_plan']) == plan['direct_build_plan_sha256']
assert sha(plan['direct_build_runner']) == plan['direct_build_runner_sha256']
preparation = read(A / 'preparation-inputs.json')
rehash(preparation['files'])
fallback = read(plan['direct_build_plan'])
assert fallback['contract'] == 'direct-lean-proof-artifacts-v1'
assert len(fallback['owned_modules']) == 121 and len(fallback['baseline_modules']) == 109
assert {r['module'] for r in fallback['owned_modules']} == set(plan['owned_modules'])
root_review_path = I / 'main-proof-fallback-plan/root-review.json'
root_review = read(root_review_path)
assert root_review['status'] == 'passed' and root_review['unresolved'] == []
rehash(root_review['reviewed_files'])
assert root_review['reviewed_files'][plan['direct_build_plan']] == sha(plan['direct_build_plan'])
assert root_review['reviewed_files'][plan['direct_build_runner']] == sha(plan['direct_build_runner'])
adoption_path = I / 'main-proof-fallback-plan/adoption.json'
adoption = read(adoption_path)
assert adoption['status'] == 'adopted-after-owned-lake-stop'
assert adoption['owned_lake_execution_stopped'] and adoption['no_owned_compiler_children']
assert adoption['review_sha256'] == sha(root_review_path)
assert adoption['plan_sha256'] == sha(plan['direct_build_plan'])
assert read(adoption['prior_lake_result'])['status'] == 'failed'
assert adoption['prior_lake_result_sha256'] == sha(adoption['prior_lake_result'])

# Exact collector/provenance algorithm inheritance, with changed mode reporting only.
before = (V2 / 'verify.py').read_text()
after = (A / 'verify.py').read_text()
assert before.replace("'project_artifacts_main_Lake_only':True,", "'project_artifacts_main_tree_only':True,'owned_artifact_build_mode':'direct-lean-no-c','full_lake_build_success':False,'native_c_requested':False,") == after
runner = (A / 'run.py').read_text()
assert runner.index('verify_receipts(plan,app,a.receipt)') < runner.index('probe=subprocess.run')
assert "'receipt_direct.py'" in runner and "{'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}" in runner
assert runner.count('verify_receipt_conditions(receipt_conditions)') == 2
receipt = (A / 'receipt_direct.py').read_text()
for required in (
    "build['status'] == 'direct-proof-artifact-build-passed'",
    "build['full_lake_build_success'] is False",
    "len(names) == len(set(names)) == 121",
    "len(base_names) == len(set(base_names)) == 109",
    "assert len(archive) == 726",
    "assert len(stages) == 121",
    "assert stage_inputs['project_input_locations'] == base_locations + published",
    "assert fresh_locations == cohort(name,stage/'fresh-output')",
    "assert published_locations == cohort(name,main)",
    "assert fresh_locations[0]['exists'] and fresh_locations[3]['exists']",
    "assert a['exists'] == b['exists'] and a.get('sha256') == b.get('sha256')",
    "assert dep in set(base_names) | completed",
):
    # The final dependency condition is one conjunct in the actual source.
    if required.startswith('assert dep '):
        assert 'dep in set(base_names) | completed' in receipt
    else:
        assert required in receipt, required

# Independently retraverse installed imports, including the corrected raw umbrella.
manifest = read(plan['source_manifest'])
app = read(plan['application_plan'])
expected_sources = {r['module']: r['source_sha256'] for r in app['install_sources']}
owned = set(plan['owned_modules'])
seen, todo, external = set(), ['NativeJointRaw'], set()
while todo:
    name = todo.pop()
    if name in seen:
        continue
    seen.add(name)
    path = R / 'Joint' / (name + '.lean') if name in owned else R / Path(*name.split('.')).with_suffix('.lean')
    assert path.resolve() == path
    assert sha(path) == (expected_sources[name] if name in owned else manifest['modules'][name]['source_sha256'])
    for line in path.read_text().splitlines():
        match = re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$', line)
        if match:
            for dep in match[1].split('--', 1)[0].split():
                if dep in owned or dep in manifest['modules']:
                    todo.append(dep)
                else:
                    external.add(dep)
assert seen == set(plan['raw_project_modules']) and len(seen) == 99 and external == {'Init'}
catalog = read(A / 'provenance-catalog.json')
assert len(catalog['packages']) == 12 and len({p['manifest'] for p in catalog['packages']}) == 11

reviewed = dict(checks['files'])
for path in (A / 'preparation-checks.json', Path(origin['review']), root_review_path, adoption_path,
             Path(plan['direct_build_plan']), Path(plan['direct_build_runner']), Path(__file__)):
    reviewed[str(path)] = sha(path)
report = {
    'status': 'independent-audit-plan-review-passed', 'reviewer': 'foundation_status',
    'time_utc': datetime.now(timezone.utc).isoformat(), 'unresolved': [], 'reviewed_files': reviewed,
    'contract': 'Distinct direct Lean proof-artifact audit; not the earlier full-Lake-success contract.',
    'checks': {'stable_preparation_files': 12, 'Python_sources_parsed': 5, 'preparation_pins_rehashed': len(preparation['files']), 'owned_modules': 121, 'baseline_modules': 109, 'raw_installed_source_files_retraversed': 99, 'raw_external_direct_imports': ['Init'], 'frozen_audit_baselines': 12, 'frozen_packages': 11, 'Lean_probe_or_collector_executed_by_review': False},
    'findings': [
        'The complete collectors and frozen provenance catalog are byte-identical to reviewed v2. The independent graph/axiom verifier changes only explicit output mode labels.',
        'Concrete direct-build helper and root adoption schema match the new receipt validator; failed prior full-Lake receipt and historical input pins remain mandatory.',
        'The 121 successful stages, exact commands and source snapshots, dependency order/resolution, all fresh/published five-location cohorts, 109-dependency baseline and 726-location prior archive are checked individually before probing.',
        'All present files and publication/dependency/owned-trace absence conditions are carried into the audit and revalidated after collection. Main project physical source/artifact containment and no verification/candidate fallback remain enforced.',
        'Fresh primary and ilean are required by this exact contract. Omitting ilean would require a separate explicit contract/review; this approval does not authorize silent omission.',
        'Raw source closure was independently reconstructed as 98 existing project modules plus NativeJointRaw, with external Init alone.',
    ],
    'scope_limits': [
        'Plan and gate review only. The live direct build must reach terminal success and the collector/provenance audit must subsequently pass before claiming integration evidence.',
        'Direct proof-artifact success is not a completed full NativeJoint Lake/native-C build; that earlier attempt is preserved as unsuccessful.',
        'The original 166-source Concise checker remains a separate unchanged contract; later halving/foundation packages are outside this initial 121-module installation.',
        'Semantic interpretation, admission, historical theorem suppliers and measured Lean axioms remain; foundational closure and whole-datum uniqueness are not claimed.',
    ],
    'review_observation': 'A read-only metadata inspection initially used the README example filename root-independent-review.json; actual bound root review is root-review.json. No collection or source mutation resulted.',
    'source_or_artifact_changes': False,
}
out = A / 'reviews/foundation-status-plan-review.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'path': str(out), 'sha256': sha(out), 'plan_sha256': sha(A / 'plan.json'), 'checks': report['checks']}))
