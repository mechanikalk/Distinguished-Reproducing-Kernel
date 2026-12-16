"""Validate the reviewed direct Lean build without invoking a compiler or writing main files."""
from pathlib import Path
from common import A,I,R,L,sha,read,rehash,safe_roots,project_file,sidecar_rows,verify_sidecars


def verify_direct_receipts(plan, app, receipt):
    receipt = Path(receipt).resolve()
    assert receipt == Path(plan['main_build_receipt'])
    build = read(receipt)
    assert build['status'] == 'direct-proof-artifact-build-passed' and build['exit_code'] == 0
    assert build['build_mode'] == 'direct-lean-olean-only'
    assert build['full_lake_build_success'] is False and build['native_c_requested'] is False
    assert build['editor_info_requested'] is False
    assert build['original_written'] is False and Path(build['cwd']).resolve() == R
    assert build['owned_module_count'] == 121
    assert all(build[k] for k in ['all_bound_files_unchanged','all_external_files_unchanged',
        'preserved_sources_posthash_equal','all_owned_artifacts_resolve_in_main_copy'])
    assert build['lean'] == plan['compiler'] and build['lean_sha256'] == plan['compiler_sha256']
    assert Path(build['lake']) == L/'bin/lake' and build['lake_sha256'] == sha(L/'bin/lake')
    fallback_path = Path(plan['direct_build_plan']); fallback = read(fallback_path)
    assert sha(fallback_path) == plan['direct_build_plan_sha256']
    assert sha(plan['direct_build_runner']) == plan['direct_build_runner_sha256']
    assert fallback['contract'] == 'direct-lean-olean-only-v2'
    assert Path(fallback['root']) == R and Path(fallback['integration_root']) == I
    main = R/'.lake/build/lib/lean'; output = receipt.parent
    assert Path(fallback['output_root']) == output and Path(fallback['main_artifact_root']) == main
    assert Path(fallback['toolchain']) == L
    roots = safe_roots(build['LEAN_PATH'])
    assert build['LEAN_PATH'] == fallback['LEAN_PATH'] and roots[0] == main and roots[-1] == L/'lib/lean'
    owned = fallback['owned_modules']; base = fallback['baseline_modules']
    names = [r['module'] for r in owned]; base_names = [r['module'] for r in base]
    assert len(names) == len(set(names)) == 121 and set(names) == set(plan['owned_modules'])
    assert len(base_names) == len(set(base_names)) == 109 and not set(names) & set(base_names)
    manifest = read(plan['source_manifest'])
    assert set(base_names) == set(manifest['modules']) - set(names)
    source_files = {r['target']:r['source_sha256'] for r in app['install_sources']}
    dependency_sources = {r['source']:r['source_sha256'] for r in base}
    assert source_files == {r['source']:r['source_sha256'] for r in owned} == build['source_files']
    assert dependency_sources == build['dependency_sources']
    for row in owned + base:
        name = row['module']
        src = R/'Joint'/(name+'.lean') if name in names else R/Path(*name.split('.')).with_suffix('.lean')
        assert row['source'] == str(src)
        project_file(src, R/'Joint' if name in names else R/name.split('.')[0])
        assert row['main_artifact'] == str(main/Path(*name.split('.')).with_suffix('.olean'))
        if name in manifest['modules']: assert row['source_sha256'] == manifest['modules'][name]['source_sha256']
    rehash(source_files); rehash(dependency_sources)
    assert sha(R/'lakefile.lean') == app['lake_config']['after_sha256']
    preservation = app['main166_preservation']['unchanged_source_and_checker_files']
    rehash(preservation)
    pins = {str(receipt):sha(receipt), **source_files, **dependency_sources, **preservation}
    conditions = {'absent_sidecars':[], 'import_sidecars':[]}

    def pin(path, expected=None):
        path = Path(path)
        value = sha(path)
        if expected is not None: assert value == expected, str(path)
        assert str(path) not in pins or pins[str(path)] == value
        pins[str(path)] = value
        return path

    def bound_json(path, expected=None):
        return read(pin(path, expected))

    def carry(files):
        rehash(files)
        for path, value in files.items():
            assert path not in pins or pins[path] == value
            pins[path] = value

    def locations(rows, expected_paths=None):
        assert len({r['path'] for r in rows}) == len(rows)
        if expected_paths is not None: assert {r['path'] for r in rows} == set(map(str,expected_paths))
        verify_sidecars(rows)
        for row in rows:
            path = Path(row['path'])
            assert not path.is_symlink(), str(path)
            if path.is_relative_to(main): project_file(path, main)
            if row['exists']: pin(path,row['sha256'])
            else: assert not path.exists(), str(path)
        conditions['import_sidecars'].extend(rows)

    def cohort(name, directory):
        primary = Path(directory)/Path(*name.split('.')).with_suffix('.olean')
        row = {'module':name, 'path':str(primary), 'exists':primary.is_file()}
        if row['exists']: row['sha256'] = sha(primary)
        return [row] + sidecar_rows(name,primary)

    def artifacts(rows, module_rows):
        assert len(rows) == len(module_rows) and len({r['module'] for r in rows}) == len(rows)
        by_name = {r['module']:r for r in module_rows}
        assert set(r['module'] for r in rows) == set(by_name)
        for row in rows:
            source = by_name[row['module']]
            assert row['source'] == source['source'] and row['source_sha256'] == source['source_sha256']
            assert row['artifact'] == source['main_artifact']
            project_file(Path(row['artifact']),main)
            pin(row['artifact'], row['artifact_sha256'])

    for path in [fallback_path,Path(plan['direct_build_runner']),A/'v2-origin.json',A/'v3-origin.json']:
        pin(path)
    carry(fallback['pins'])
    inputs = bound_json(output/'inputs.json', build['inputs_sha256'])
    carry(inputs['files'])
    assert inputs['source_files'] == source_files and inputs['dependency_sources'] == dependency_sources
    assert inputs['LEAN_PATH'] == build['LEAN_PATH']
    external_path = I/'strict-build/external-catalog.json'
    assert inputs['external_catalog'] == str(external_path)
    external = bound_json(external_path,inputs['external_catalog_sha256'])
    carry(external['files']); locations(external['absent_sidecars'])

    install_path = Path(plan['installation_receipt'])
    assert build['installation_receipt'] == str(install_path)
    install = bound_json(install_path,build['installation_receipt_sha256'])
    assert install['status'] == 'passed' and install['installed_source_count'] == 121
    assert install['approved_plan_sha256'] == plan['application_plan_sha256']
    assert install['source_files'] == source_files and install['all_bound_files_unchanged']
    assert install['preserved_existing_sources_and_checker_unchanged']
    carry(install['preserved_files'])
    fresh_path = Path(plan['fresh_candidate_gate']); fresh = bound_json(fresh_path,install['fresh_build_gate_sha256'])
    assert fresh['status'] == 'fresh-project-source-build-passed' and fresh['stages'] == 230
    assert fresh['all_sources_exact_reviewed_candidate'] and fresh['no_prior_project_artifact_fallback']

    adoption_path = Path(build['adoption_receipt'])
    assert inputs['adoption_receipt'] == str(adoption_path)
    adoption = bound_json(adoption_path,build['adoption_receipt_sha256'])
    assert inputs['adoption_receipt_sha256'] == sha(adoption_path)
    assert adoption['status'] == 'adopted-proof-only-after-owned-stops'
    assert adoption['owned_lake_execution_stopped'] and adoption['no_owned_compiler_children']
    assert adoption['owned_direct_execution_stopped'] and adoption['no_owned_direct_compiler_children']
    assert adoption['plan_sha256'] == sha(fallback_path)
    reviews = []
    for path, digest in inputs['files'].items():
        if digest == adoption['review_sha256']:
            review = bound_json(path,digest)
            if isinstance(review,dict) and review.get('status') == 'passed' and review.get('unresolved') == []:
                reviewed = review.get('reviewed_files',{})
                if reviewed.get(str(fallback_path)) == sha(fallback_path) and reviewed.get(plan['direct_build_runner']) == plan['direct_build_runner_sha256']:
                    carry(reviewed); reviews.append(path)
    assert len(reviews) == 1, 'Missing or ambiguous root adoption review'
    prior_path = I/'main-application/main-lake-build/result.json'
    assert build['prior_lake_result'] == inputs['prior_lake_result'] == str(prior_path)
    prior = bound_json(prior_path,build['prior_lake_result_sha256'])
    assert prior['status'] == 'failed'
    assert adoption['prior_lake_result_sha256'] == inputs['prior_lake_result_sha256'] == sha(prior_path)
    pin(prior_path.parent/'output.log')
    historical = bound_json(prior_path.parent/'inputs.json')
    carry(historical['files'])
    assert historical['source_files'] == source_files
    if 'output_log_sha256' in prior:
        pin(prior.get('output_log',str(prior_path.parent/'output.log')),prior['output_log_sha256'])

    prior_direct_path = I/'main-application/main-proof-build/result.json'
    assert build['prior_direct_result'] == inputs['prior_direct_result'] == str(prior_direct_path)
    prior_direct = bound_json(prior_direct_path,build['prior_direct_result_sha256'])
    assert prior_direct['status'] == 'failed' and prior_direct['full_lake_build_success'] is False
    assert adoption['prior_direct_result_sha256'] == inputs['prior_direct_result_sha256'] == sha(prior_direct_path)
    prior_direct_inputs = bound_json(prior_direct_path.parent/'inputs.json')
    carry(prior_direct_inputs['files'])
    assert prior_direct_inputs['source_files'] == source_files and prior_direct_inputs['dependency_sources'] == dependency_sources
    # Historical stage evidence is preserved as bytes, not mistaken for current artifacts.
    for stage in sorted((prior_direct_path.parent/'stages').iterdir()):
        if stage.is_dir():
            for filename in ['inputs.json','command.json','process.json','output.log','compiler-result.json','result.json','deps.stdout','deps.stderr']:
                if (stage/filename).is_file(): pin(stage/filename)

    baseline_path = output/'baseline-lake/result.json'
    assert build['baseline_result'] == str(baseline_path)
    baseline = bound_json(baseline_path,build['baseline_result_sha256'])
    assert baseline['status'] == 'passed' and baseline['exit_code'] == 0
    assert baseline['command'] == fallback['baseline_command'] == [str(L/'bin/lake'),'--rehash','--wfail','build'] + base_names
    assert baseline['modules'] == base_names and baseline['source_files'] == dependency_sources
    assert baseline['all_bound_files_unchanged'] and baseline['fresh_source_build_receipt'] == str(fresh_path)
    assert baseline['fresh_source_build_sha256'] == sha(fresh_path)
    pin(baseline['output_log'],baseline['output_log_sha256'])
    baseline_initial = bound_json(baseline_path.parent/'compiler-result.json')
    assert all(baseline[k] == v for k,v in baseline_initial.items())
    base_artifacts = build['dependency_artifacts']; artifacts(base_artifacts,base)
    base_locations = build['dependency_locations']
    assert baseline['dependency_artifacts'] == base_artifacts and baseline['artifact_locations'] == base_locations
    assert base_locations == [r for n in base_names for r in cohort(n,main)] and len(base_locations) == 545
    locations(base_locations)
    assert set(baseline['trace_files']) == {str(Path(r['main_artifact']).with_suffix('.trace')) for r in base}
    carry(baseline['trace_files'])
    assert all(read(p).get('synthetic') is False for p in baseline['trace_files'])

    archive_path = output/'prior-owned-locations.json'
    assert build['archive_manifest'] == str(archive_path)
    archive = bound_json(archive_path,build['archive_manifest_sha256'])
    archived = bound_json(output/'prior-owned-archived.json')
    assert archived['status'] == 'archived-and-removed' and archived['locations'] == str(archive_path)
    assert archived['locations_sha256'] == sha(archive_path) and archived['all_owned_primary_sidecar_and_trace_locations_absent']
    expected_archive = {str(p):n for n in names for p in
        [main/(n+ext) for ext in ['.olean','.olean.private','.olean.server','.ilean','.ir','.trace']]}
    assert len(archive) == 726 and {r['path']:r['module'] for r in archive} == expected_archive
    for row in archive:
        if row['exists']:
            path = output/'prior-owned-artifacts'/Path(row['path']).relative_to(main)
            assert row['archive'] == str(path) and row['archive_sha256'] == row['sha256']
            pin(path,row['sha256'])
    for name in names:
        trace = main/(name+'.trace'); assert not trace.exists(), str(trace)
        conditions['absent_sidecars'].append(str(trace))

    artifact_rows = build['owned_artifacts']; artifacts(artifact_rows,owned)
    sides = build['import_sidecars']
    assert len(sides) == 484 and sides == [r for n in names for r in sidecar_rows(n,main/(n+'.olean'))]
    locations(sides)
    for key, filename, expected in [('owned_artifacts','owned-artifacts.json',artifact_rows),
        ('import_sidecars','import-sidecars.json',sides),('dependency_artifacts','dependency-artifacts.json',base_artifacts),
        ('dependency_locations','dependency-locations.json',base_locations),('stages','stages.json',build['stages'])]:
        assert bound_json(output/filename,build[key+'_sha256']) == expected

    stages = build['stages']; assert len(stages) == 121
    published = []; completed = set()
    for index,(row,stage_row) in enumerate(zip(owned,stages)):
        name = row['module']; stage = output/'stages'/f'{index:03d}-{name}'
        assert stage_row['index'] == index and stage_row['module'] == name and stage_row['exit_code'] == 0
        assert stage_row['source_sha256'] == row['source_sha256']
        assert stage_row['artifact'] == row['main_artifact'] and stage_row['artifact_sha256'] == sha(row['main_artifact'])
        assert stage_row['result'] == str(stage/'result.json')
        result = bound_json(stage/'result.json',stage_row['result_sha256'])
        assert result['status'] == 'passed' and result['exit_code'] == 0 and result['index'] == index and result['module'] == name
        assert result['source'] == row['source'] and result['source_sha256'] == row['source_sha256']
        snapshot = stage/(name+'.lean'); assert result['source_snapshot'] == str(snapshot)
        pin(snapshot,row['source_sha256'])
        command = [str(L/'bin/lean'),'-DwarningAsError=true','-R',str(R/'Joint'),'-o',str(stage/'fresh-output'/(name+'.olean')),row['source']]
        assert result['command'] == command and result['LEAN_PATH'] == build['LEAN_PATH']
        assert result['full_lake_build_success'] is False and result['native_c_requested'] is False
        assert result['editor_info_requested'] is False
        assert result['all_project_inputs_unchanged'] and result['all_source_and_metadata_pins_unchanged']
        pin(result['output_log'],result['output_log_sha256'])
        initial = bound_json(stage/'compiler-result.json')
        assert all(result[k] == v for k,v in initial.items())
        stage_inputs = bound_json(stage/'inputs.json',result['inputs_sha256'])
        assert stage_inputs['source'] == row['source'] and stage_inputs['source_sha256'] == row['source_sha256']
        assert stage_inputs['source_snapshot'] == str(snapshot) and stage_inputs['command'] == command
        assert stage_inputs['LEAN_PATH'] == build['LEAN_PATH']
        assert stage_inputs['common_inputs_sha256'] == sha(output/'inputs.json')
        assert stage_inputs['baseline_result_sha256'] == sha(baseline_path)
        assert stage_inputs['project_input_locations'] == base_locations + published
        assert stage_inputs['deps_command'] == [str(L/'bin/lean'),'--deps',row['source']]
        pin(stage/'deps.stdout',stage_inputs['deps_stdout_sha256']); pin(stage/'deps.stderr',stage_inputs['deps_stderr_sha256'])
        direct = stage_inputs['resolved_direct_imports']; assert direct == result['resolved_direct_imports']
        assert [r['path'] for r in direct] == [s.strip() for s in (stage/'deps.stdout').read_text().splitlines() if s.strip()]
        project_dependencies = set()
        for dependency in direct:
            path = Path(dependency['path']); assert path.resolve() == path
            pin(path,dependency['sha256'])
            if path.is_relative_to(main):
                dep = '.'.join(path.relative_to(main).with_suffix('').parts)
                assert dependency['module'] == dep and dep in set(base_names) | completed
                project_dependencies.add(dep)
            else:
                assert dependency['module'] is None and external['files'].get(str(path)) == dependency['sha256']
        assert project_dependencies == set(row['project_dependencies'])
        fresh_locations = result['fresh_output_locations']; published_locations = result['published_locations']
        assert fresh_locations == cohort(name,stage/'fresh-output')
        assert published_locations == cohort(name,main)
        assert fresh_locations[0]['exists']
        for a,b in zip(fresh_locations,published_locations):
            assert a['exists'] == b['exists'] and a.get('sha256') == b.get('sha256')
        locations(fresh_locations); locations(published_locations)
        published += published_locations; completed.add(name)
    assert len(completed) == 121 and len(published) == 605
    rehash(pins)
    # Keep every publication/dependency absence under the runner's post-collection gate too.
    conditions['import_sidecars'] = list({r['path']:r for r in conditions['import_sidecars']}.values())
    verify_sidecars(conditions['import_sidecars'])
    return build,roots,pins,conditions
