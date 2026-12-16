"""Read-only independent correction review; no Lean, Lake, probe or audit execution."""
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, json, re

A = Path(__file__).resolve().parents[1]
I = A.parent
R = I.parents[1]
H = A / 'preparation-history/raw-project-closure-v1'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
prior_path = A / 'reviews/foundation-status-plan-review.json'
assert sha(prior_path) == '73cf806421cdcf8fe75941325a2fa7b0abd1f9f32d9f91fd1fc7c52355253028'
assert sha(H / prior_path.name) == sha(prior_path)
prior = read(prior_path)
changed = {'plan.json', 'prepare.py', 'common.py', 'README.md'}
for path, expected in prior['reviewed_files'].items():
    p = Path(path)
    if p.parent == A and p.name in changed:
        assert sha(H / p.name) == expected
    else:
        assert sha(p) == expected, p

plan = read(A / 'plan.json')
old_plan = read(H / 'plan.json')
manifest = read(plan['source_manifest'])
build_plan = read(I / 'build-plan.json')
corrected = sorted((set(manifest['raw_import_closure']) & set(manifest['modules'])) | {'NativeJointRaw'})
assert corrected == plan['raw_project_modules']
assert set(corrected) == set(build_plan['raw_project_modules']) and len(build_plan['raw_project_modules']) == 99
assert len(corrected) == 99 and 'Init' not in corrected and 'NativeJointRaw' in corrected
assert set(old_plan['raw_project_modules']) - set(corrected) == {'Init'}
assert set(corrected) - set(old_plan['raw_project_modules']) == {'NativeJointRaw'}
assert {k:v for k,v in plan.items() if k != 'raw_project_modules'} == {k:v for k,v in old_plan.items() if k != 'raw_project_modules'}
expected_common = (H / 'common.py').read_text().replace(
    " assert plan['raw_project_modules']==manifest['raw_import_closure'] and len(plan['raw_project_modules'])==99",
    " assert set(plan['raw_project_modules'])==(set(manifest['raw_import_closure']) & set(manifest['modules'])) | {plan['raw_umbrella']}\n assert len(plan['raw_project_modules'])==99").replace(
    "if n.startswith('NativeJoint') else", "if n in plan['owned_modules'] else").replace(
    "assert seen==set(plan['raw_project_modules'])|{plan['raw_umbrella']}", "assert seen==set(plan['raw_project_modules'])")
assert (A / 'common.py').read_text() == expected_common
assert (A / 'prepare.py').read_text() == (H / 'prepare.py').read_text().replace(
    "'raw_project_modules':manifest['raw_import_closure']", "'raw_project_modules':sorted((set(manifest['raw_import_closure']) & set(manifest['modules'])) | {'NativeJointRaw'})")
assert (A / 'README.md').read_text() == (H / 'README.md').read_text().replace(
    '(99 project modules plus its umbrella, only Init external direct imports)', '(99 project modules including its umbrella, only Init external direct imports)')
for name in ('Audit.lean', 'Probe.lean', 'run.py', 'verify.py', 'provenance-catalog.json', 'preparation-inputs.json'):
    assert sha(A / name) == sha(H / name), name
for name in ('prepare.py', 'common.py', 'run.py', 'verify.py'):
    ast.parse((A / name).read_text())
preparation = read(A / 'preparation-inputs.json')
for path, expected in preparation['files'].items():
    assert sha(path) == expected, path

# Reconstruct from installed source bytes independently of the production helper.
owned = set(plan['owned_modules'])
seen, pending, external, source_pins = set(), ['NativeJointRaw'], set(), {}
while pending:
    name = pending.pop()
    if name in seen:
        continue
    seen.add(name)
    path = R / 'Joint' / (name + '.lean') if name in owned else R / Path(*name.split('.')).with_suffix('.lean')
    assert path.resolve().is_relative_to(R) and path.is_file(), path
    source_pins[str(path)] = sha(path)
    expected = next(r['source_sha256'] for r in read(plan['application_plan'])['install_sources'] if r['module'] == name) if name in owned else manifest['modules'][name]['source_sha256']
    assert sha(path) == expected, path
    for line in path.read_text().splitlines():
        match = re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$', line)
        if match:
            for dep in match[1].split('--', 1)[0].split():
                if dep in manifest['modules'] or dep in owned:
                    pending.append(dep)
                else:
                    external.add(dep)
assert seen == set(corrected) and len(seen) == 99
assert external == {'Init'}
preflight = read(A / 'installed-source-closure-preflight.json')
assert preflight['project_modules'] == sorted(seen)
assert preflight['external_direct_imports'] == sorted(external)
assert preflight['files'] == source_pins

stable_names = ('plan.json', 'provenance-catalog.json', 'preparation-inputs.json', 'Audit.lean', 'Probe.lean', 'prepare.py', 'common.py', 'run.py', 'verify.py', 'README.md')
reviewed = {str(A / n): sha(A / n) for n in stable_names}
for p in (prior_path, H / 'reason.json', I / 'build-plan.json', A / 'installed-source-closure-preflight.json', Path(__file__)):
    reviewed[str(p)] = sha(p)
for p in (Path(plan['application_plan']), Path(plan['source_manifest']), Path(preparation['collector_template']), I / 'main-application/apply.py', I / 'main-application/run_main_lake.py'):
    reviewed[str(p)] = sha(p)
report = {
    'status': 'independent-audit-plan-review-passed', 'reviewer': 'foundation_status',
    'time_utc': datetime.now(timezone.utc).isoformat(), 'unresolved': [], 'reviewed_files': reviewed,
    'supersedes_execution_approval': {'path': str(prior_path), 'sha256': sha(prior_path), 'reason': 'The v1 review missed that raw_import_closure included external Init rather than the new NativeJointRaw umbrella. Its raw-project count and closure gate were incorrect; this v2 correction is required before execution.'},
    'correction': {'old_raw_entries': 99, 'old_actual_project_entries': 98, 'removed_external_entry': 'Init', 'added_project_entry': 'NativeJointRaw', 'correct_project_entries_including_umbrella': 99, 'external_direct_imports': ['Init'], 'owned_source_path_test': 'Membership in the exact planned owned-module set, not a module-name prefix.'},
    'checks': {'owned_modules': 121, 'installed_raw_source_files_independently_traversed_and_hashed': 99, 'raw_source_closure_matches_build_plan': True, 'preparation_pins_rehashed': len(preparation['files']), 'unchanged_collector_probe_runner_verifier_and_catalog': True, 'frozen_audit_baselines': 12, 'frozen_packages': 11, 'Lean_Lake_probe_or_collector_executed': False},
    'inherited_verified_policy': prior['findings'],
    'scope_limits': prior['scope_limits'],
    'source_or_artifact_edits': False,
}
out = A / 'reviews/foundation-status-plan-review-v2.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'path': str(out), 'sha256': sha(out), 'plan_sha256': sha(A / 'plan.json'), 'checks': report['checks']}))
