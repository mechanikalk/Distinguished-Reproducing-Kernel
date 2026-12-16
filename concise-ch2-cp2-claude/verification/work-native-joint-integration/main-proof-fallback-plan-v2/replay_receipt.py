#!/usr/bin/env python3
"""Read-only replay of terminal proof-build records; writes only a new report."""
from pathlib import Path
import hashlib, json

P = Path(__file__).resolve().parent
I = P.parent
R = I.parent.parent
B = I / 'main-application/main-proof-build-no-ilean'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
files = {}
absent = set()

def pin(path, expected=None):
    path = str(Path(path))
    if expected is None:
        expected = sha(path)
    assert path not in files or files[path] == expected, ('conflicting pin', path)
    files[path] = expected

def locations(rows):
    for row in rows:
        p = Path(row['path'])
        assert p.resolve() == p
        if row['exists']:
            pin(p, row['sha256'])
        else:
            absent.add(str(p))

def main():
    plan = read(P / 'plan.json'); receipt = read(B / 'result.json')
    assert receipt['status'] == 'direct-proof-artifact-build-passed'
    assert receipt['build_mode'] == 'direct-lean-olean-only'
    assert receipt['exit_code'] == 0 and receipt['owned_module_count'] == 121
    assert receipt['full_lake_build_success'] is False
    assert receipt['native_c_requested'] is False and receipt['editor_info_requested'] is False
    assert receipt['all_bound_files_unchanged'] and receipt['all_external_files_unchanged']
    assert receipt['preserved_sources_posthash_equal'] and receipt['all_owned_artifacts_resolve_in_main_copy']
    pin(B / 'result.json'); pin(P / 'plan.json'); pin(__file__)
    for path, h in plan['pins'].items(): pin(path, h)
    for key in ('adoption_receipt', 'prior_lake_result', 'prior_direct_result', 'baseline_result', 'archive_manifest', 'installation_receipt'):
        pin(receipt[key], receipt[key + '_sha256'])
    for name, key in [('inputs.json', 'inputs_sha256'), ('owned-artifacts.json', 'owned_artifacts_sha256'),
                      ('import-sidecars.json', 'import_sidecars_sha256'), ('dependency-artifacts.json', 'dependency_artifacts_sha256'),
                      ('dependency-locations.json', 'dependency_locations_sha256'), ('stages.json', 'stages_sha256')]:
        pin(B / name, receipt[key])
    common = read(B / 'inputs.json')
    for path, h in common['files'].items(): pin(path, h)
    assert receipt['source_files'] == {r['source']: r['source_sha256'] for r in plan['owned_modules']}
    assert receipt['dependency_sources'] == {r['source']: r['source_sha256'] for r in plan['baseline_modules']}
    baseline = read(receipt['baseline_result'])
    assert baseline['status'] == 'passed' and baseline['exit_code'] == 0
    assert baseline['command'] == plan['baseline_command']
    assert baseline['modules'] == [r['module'] for r in plan['baseline_modules']]
    pin(baseline['output_log'], baseline['output_log_sha256'])
    locations(baseline['artifact_locations'])
    for path, h in baseline['trace_files'].items(): pin(path, h)
    assert baseline['dependency_artifacts'] == receipt['dependency_artifacts']
    assert baseline['artifact_locations'] == receipt['dependency_locations']
    assert len(receipt['dependency_artifacts']) == 109 and len(receipt['dependency_locations']) == 545
    base_names = {r['module'] for r in plan['baseline_modules']}
    done = set(base_names); published = []; artifacts = []
    assert len(receipt['stages']) == 121
    for index, (planned, summary) in enumerate(zip(plan['owned_modules'], receipt['stages'])):
        assert summary['module'] == planned['module'] and summary['index'] == index and summary['exit_code'] == 0
        pin(summary['result'], summary['result_sha256'])
        stage = read(summary['result']); directory = Path(summary['result']).parent
        assert stage['status'] == 'passed' and stage['exit_code'] == 0 and stage['index'] == index
        assert stage['module'] == planned['module'] and stage['source'] == planned['source']
        assert stage['source_sha256'] == planned['source_sha256']
        assert stage['LEAN_PATH'] == plan['LEAN_PATH']
        assert stage['native_c_requested'] is False and stage['editor_info_requested'] is False
        primary = directory / 'fresh-output' / (planned['module'] + '.olean')
        expected = [str(Path(plan['toolchain']) / 'bin/lean'), '-DwarningAsError=true', '-R', str(R / 'Joint'),
                    '-o', str(primary), planned['source']]
        assert stage['command'] == expected
        pin(stage['source'], stage['source_sha256']); pin(stage['source_snapshot'], stage['source_sha256'])
        pin(stage['output_log'], stage['output_log_sha256']); pin(directory / 'inputs.json', stage['inputs_sha256'])
        inp = read(directory / 'inputs.json')
        assert inp['project_input_locations'] == baseline['artifact_locations'] + published
        assert inp['resolved_direct_imports'] == stage['resolved_direct_imports']
        assert inp['common_inputs_sha256'] == receipt['inputs_sha256']
        assert inp['baseline_result_sha256'] == receipt['baseline_result_sha256']
        pin(directory / 'deps.stdout', inp['deps_stdout_sha256']); pin(directory / 'deps.stderr', inp['deps_stderr_sha256'])
        direct_project = set()
        for dep in stage['resolved_direct_imports']:
            pin(dep['path'], dep['sha256'])
            if dep['module'] is not None:
                assert dep['module'] in done
                assert Path(dep['path']) == Path(plan['main_artifact_root']) / Path(*dep['module'].split('.')).with_suffix('.olean')
                direct_project.add(dep['module'])
        assert direct_project == set(planned['project_dependencies'])
        fresh = stage['fresh_output_locations']; output = stage['published_locations']
        assert len(fresh) == len(output) == 5 and fresh[0]['exists']
        for a, b in zip(fresh, output):
            assert a['exists'] == b['exists'] and a.get('sha256') == b.get('sha256')
            assert Path(b['path']) == Path(plan['main_artifact_root']) / Path(a['path']).name
        locations(fresh); locations(output)
        assert summary['artifact'] == output[0]['path'] and summary['artifact_sha256'] == output[0]['sha256']
        artifacts.append({'module': planned['module'], 'source': planned['source'], 'source_sha256': planned['source_sha256'],
                          'artifact': output[0]['path'], 'artifact_sha256': output[0]['sha256']})
        published += output; done.add(planned['module'])
    assert artifacts == receipt['owned_artifacts']
    assert [r for r in published if not r['path'].endswith('.olean')] == receipt['import_sidecars']
    assert len(receipt['import_sidecars']) == 484
    archive = read(receipt['archive_manifest']); assert len(archive) == 726
    for row in archive:
        if row['exists']: pin(row['archive'], row['archive_sha256']); assert row['archive_sha256'] == row['sha256']
    old = read(I / 'main-application/main-lake-build/inputs.json')
    assert len(old['prior_Concise_primary_artifacts']) == 166
    for path, h in old['prior_Concise_primary_artifacts'].items(): pin(path, h)
    for path, h in old['preserved_source_files'].items(): pin(path, h)
    for path, h in files.items(): assert Path(path).is_file() and sha(path) == h, path
    for path in absent: assert not Path(path).exists(), path
    report = {'status': 'passed', 'unresolved': [], 'owned_stages': 121, 'existing_dependency_modules': 109,
              'all_121_strict_compiler_exits_verified': True, 'all_source_snapshot_result_log_output_pins_rehashed': True,
              'all_direct_project_imports_main_only_and_topological': True, 'all_fresh_and_published_five_location_cohorts_match': True,
              'original166_Concise_primary_artifacts_unchanged': True, 'preserved_source_pins_unchanged': True,
              'bound_existing_files': len(files), 'bound_absent_locations': len(absent), 'reviewed_files': files,
              'scope': 'Independent record/hash replay; declaration ownership/axioms await the separate proof-only integration audit.'}
    dest = P / 'post-build-replay.json'; assert not dest.exists()
    dest.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'report_sha256': sha(dest), 'files': len(files), 'absent': len(absent)}))

if __name__ == '__main__':
    main()
