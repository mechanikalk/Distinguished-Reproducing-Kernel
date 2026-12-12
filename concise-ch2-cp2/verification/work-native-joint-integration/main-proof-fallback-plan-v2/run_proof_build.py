#!/usr/bin/env python3
"""Distinct reviewed primary-only Lean build; no C or editor-reference output."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, time

P = Path(__file__).resolve().parent
I = P.parent
R = I.parent.parent
SIDE = ('.olean.private', '.olean.server', '.ilean', '.ir')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def save(p, value):
    require(not p.exists(), f'Refusing to replace evidence: {p}')
    p.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

def exact(files):
    for p, h in files.items():
        require(Path(p).is_file() and sha(p) == h, f'Changed bound file: {p}')

def location(path, module):
    require(not path.is_symlink(), f'Symlink output: {path}')
    row = {'module': module, 'path': str(path), 'exists': path.exists()}
    if row['exists']:
        require(path.is_file(), f'Non-file output: {path}')
        row['sha256'] = sha(path)
    return row

def cohort(root, module):
    primary = root / Path(*module.split('.')).with_suffix('.olean')
    return [location(primary, module)] + [location(primary.with_suffix(s), module) for s in SIDE]

def check_locations(rows):
    for row in rows:
        p = Path(row['path'])
        require(not p.is_symlink() and p.exists() == row['exists'], f'Changed location: {p}')
        if row['exists']:
            require(sha(p) == row['sha256'], f'Changed artifact: {p}')

def run(command, cwd, env, directory):
    save(directory / 'command.json', {'command': command, 'cwd': str(cwd), 'LEAN_PATH': env.get('LEAN_PATH')})
    start = time.monotonic()
    with (directory / 'output.log').open('x') as log:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
        save(directory / 'process.json', {'pid': process.pid, 'command': command, 'cwd': str(cwd)})
        try:
            code = process.wait()
        except BaseException:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill(); process.wait()
            raise
    return {'command': command, 'exit_code': code, 'seconds': time.monotonic() - start,
            'output_log': str(directory / 'output.log'), 'output_log_sha256': sha(directory / 'output.log')}

def main(args):
    plan_path = P / 'plan.json'
    plan = read(plan_path)
    review = read(args.review)
    require(review['status'] == 'passed' and review.get('unresolved') == [], 'Root review is not passed')
    exact(review['reviewed_files'])
    require(review['reviewed_files'][str(plan_path)] == sha(plan_path), 'Review does not bind plan')
    require(review['reviewed_files'][str(Path(__file__).resolve())] == sha(__file__), 'Review does not bind runner')
    adoption = read(args.adoption)
    require(adoption['status'] == 'adopted-proof-only-after-owned-stops', 'Fallback not adopted')
    require(adoption['owned_lake_execution_stopped'] and adoption['no_owned_compiler_children'], 'Owned Lake execution not stopped')
    require(adoption['plan_sha256'] == sha(plan_path) and adoption['review_sha256'] == sha(args.review), 'Adoption pins differ')
    prior_lake = I / 'main-application/main-lake-build/result.json'
    require(read(prior_lake)['status'] == 'failed', 'Prior full-Lake attempt is not preserved as terminal unsuccessful')
    require(adoption['prior_lake_result_sha256'] == sha(prior_lake), 'Adoption does not bind terminal Lake receipt')
    prior_direct = I / 'main-application/main-proof-build/result.json'
    require(read(prior_direct)['status'] == 'failed', 'Prior -o/-i attempt is not preserved as unsuccessful')
    require(adoption['owned_direct_execution_stopped'] and adoption['no_owned_direct_compiler_children'], 'Prior direct compiler not stopped')
    require(adoption['prior_direct_result_sha256'] == sha(prior_direct), 'Adoption does not bind failed direct attempt')
    exact(plan['pins'])
    require(Path(plan['root']) == R and Path(plan['integration_root']) == I, 'Wrong project roots')
    L = Path(plan['toolchain']); lean = L / 'bin/lean'; lake = L / 'bin/lake'
    B = Path(plan['output_root']); main_out = Path(plan['main_artifact_root'])
    require(B == I / 'main-application/main-proof-build-no-ilean' and main_out == R / '.lake/build/lib/lean', 'Wrong output roots')
    require(main_out.resolve() == main_out and (R / 'Joint').resolve() == R / 'Joint', 'Main source/artifact root symlink')
    B.mkdir()
    owned = plan['owned_modules']; base = plan['baseline_modules']
    owned_names = {r['module'] for r in owned}; base_names = {r['module'] for r in base}
    require(len(owned) == len(owned_names) == 121 and len(base) == len(base_names) == 109, 'Wrong module scope')
    source_files = {r['source']: r['source_sha256'] for r in owned}
    dependency_sources = {r['source']: r['source_sha256'] for r in base}
    install = I / 'main-application/result.json'; installation = read(install)
    require(installation['source_files'] == source_files and installation['status'] == 'passed', 'Installed cohort mismatch')
    historical = read(I / 'main-application/main-lake-build/inputs.json')
    bound = {**historical['files'], **plan['pins'], **source_files, **dependency_sources}
    for p in [Path(__file__).resolve(), plan_path, Path(args.review).resolve(), Path(args.adoption).resolve(), prior_lake, prior_direct, lean, lake]:
        bound[str(p)] = sha(p)
    exact(bound)
    external = read(I / 'strict-build/external-catalog.json')
    exact(external['files']); check_locations(external['absent_sidecars'])
    roots = [Path(x) for x in plan['LEAN_PATH'].split(':')]
    require(roots[0] == main_out and roots[-1] == L / 'lib/lean', 'Wrong Lean search roots')
    for p in roots:
        require(p.resolve() == p and (p == main_out or p == L / 'lib/lean' or p.is_relative_to(R / '.lake/packages')), f'Forbidden import root: {p}')
    env = dict(os.environ); env.pop('LEAN_SRC_PATH', None)
    env.update(LEAN_PATH=plan['LEAN_PATH'], LEAN_SYSROOT=str(L), PATH=str(L / 'bin') + os.pathsep + env.get('PATH', ''))
    save(B / 'inputs.json', {'files': bound, 'source_files': source_files, 'dependency_sources': dependency_sources,
         'external_catalog': str(I / 'strict-build/external-catalog.json'), 'external_catalog_sha256': sha(I / 'strict-build/external-catalog.json'),
         'LEAN_PATH': plan['LEAN_PATH'], 'prior_lake_result': str(prior_lake), 'prior_lake_result_sha256': sha(prior_lake),
         'prior_direct_result': str(prior_direct), 'prior_direct_result_sha256': sha(prior_direct),
         'adoption_receipt': str(Path(args.adoption).resolve()), 'adoption_receipt_sha256': sha(args.adoption)})
    started = time.monotonic()
    baseline_dir = B / 'baseline-lake'; baseline_dir.mkdir()
    lake_env = dict(env); lake_env.pop('LEAN_PATH', None)
    command = [str(lake), '--rehash', '--wfail', 'build'] + [r['module'] for r in base]
    require(command == plan['baseline_command'], 'Baseline command changed')
    print(json.dumps({'event': 'baseline-started', 'modules': len(base)}), flush=True)
    baseline = run(command, R, lake_env, baseline_dir)
    baseline.update(status='passed' if baseline['exit_code'] == 0 else 'failed', modules=[r['module'] for r in base], source_files=dependency_sources)
    exact(bound)
    save(baseline_dir / 'compiler-result.json', baseline)
    require(baseline['status'] == 'passed', '109-module Lake baseline failed')
    base_locations = []; base_artifacts = []; traces = {}
    for row in base:
        loc = cohort(main_out, row['module']); require(loc[0]['exists'], f'Missing base artifact: {row["module"]}')
        base_locations += loc
        base_artifacts.append({'module': row['module'], 'source': row['source'], 'source_sha256': row['source_sha256'],
                               'artifact': loc[0]['path'], 'artifact_sha256': loc[0]['sha256']})
        trace = Path(loc[0]['path']).with_suffix('.trace')
        require(trace.is_file() and read(trace).get('synthetic') is False, f'Missing successful baseline trace: {trace}')
        traces[str(trace)] = sha(trace)
    baseline.update(dependency_artifacts=base_artifacts, artifact_locations=base_locations, trace_files=traces,
                    all_bound_files_unchanged=True, fresh_source_build_receipt=str(I / 'fresh-build-summary.json'),
                    fresh_source_build_sha256=sha(I / 'fresh-build-summary.json'))
    save(baseline_dir / 'result.json', baseline)
    print(json.dumps({'event': 'baseline-passed', 'seconds': baseline['seconds']}), flush=True)
    archive = B / 'prior-owned-artifacts'; archive.mkdir()
    old_locations = []; old_traces = []
    for row in owned:
        old_locations += cohort(main_out, row['module'])
        old_traces.append(location(Path(row['main_artifact']).with_suffix('.trace'), row['module']))
    archive_rows = []
    for row in old_locations + old_traces:
        a = dict(row)
        if row['exists']:
            p = Path(row['path']); target = archive / p.relative_to(main_out)
            target.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(p, target)
            require(sha(target) == row['sha256'], f'Archive copy differs: {p}')
            a.update(archive=str(target), archive_sha256=sha(target))
        archive_rows.append(a)
    save(B / 'prior-owned-locations.json', archive_rows)
    check_locations(old_locations + old_traces)
    for row in old_locations + old_traces:
        if row['exists']:
            Path(row['path']).unlink()
    save(B / 'prior-owned-archived.json', {'status': 'archived-and-removed', 'locations': str(B / 'prior-owned-locations.json'),
          'locations_sha256': sha(B / 'prior-owned-locations.json'), 'all_owned_primary_sidecar_and_trace_locations_absent':
          all(not Path(r['path']).exists() for r in old_locations + old_traces)})
    published = {}; published_locations = []; stages = []
    for index, row in enumerate(owned):
        name = row['module']; stage = B / 'stages' / f'{index:03d}-{name}'; stage.mkdir(parents=True)
        exact(bound); exact(traces); check_locations(base_locations + published_locations)
        source = Path(row['source'])
        require(source.resolve() == source and source.parent == R / 'Joint', f'Invalid installed source: {source}')
        snapshot = stage / source.name; shutil.copyfile(source, snapshot)
        require(sha(snapshot) == row['source_sha256'], 'Source snapshot differs')
        deps_command = [str(lean), '--deps', str(source)]
        probe = subprocess.run(deps_command, cwd=R, env=env, text=True, capture_output=True)
        (stage / 'deps.stdout').write_text(probe.stdout); (stage / 'deps.stderr').write_text(probe.stderr)
        require(probe.returncode == 0, f'Import resolution failed: {name}')
        paths = [Path(s.strip()) for s in probe.stdout.splitlines() if s.strip()]
        direct = []; actual_project = set()
        for p in paths:
            require(p.is_file() and p.resolve() == p, f'Invalid actual direct import: {p}')
            dep = None
            if p.is_relative_to(main_out):
                dep = '.'.join(p.relative_to(main_out).with_suffix('').parts)
                actual_project.add(dep)
                require(dep in base_names or dep in published, f'Owned dependency not freshly published: {dep}')
                if dep in owned_names:
                    require(sha(p) == published[dep]['artifact_sha256'], f'Changed fresh dependency: {dep}')
            else:
                require(str(p) in external['files'] and sha(p) == external['files'][str(p)], f'Unbound external dependency: {p}')
            direct.append({'module': dep, 'path': str(p), 'sha256': sha(p)})
        require(actual_project == set(row['project_dependencies']), f'Actual direct project imports differ: {name}')
        tmp = stage / 'fresh-output'; tmp.mkdir()
        out = tmp / (name + '.olean')
        command = [str(lean), '-DwarningAsError=true', '-R', str(R / 'Joint'), '-o', str(out), str(source)]
        save(stage / 'inputs.json', {'source': str(source), 'source_sha256': row['source_sha256'], 'source_snapshot': str(snapshot),
            'command': command, 'LEAN_PATH': plan['LEAN_PATH'], 'resolved_direct_imports': direct,
            'project_input_locations': base_locations + published_locations, 'common_inputs_sha256': sha(B / 'inputs.json'),
            'baseline_result_sha256': sha(baseline_dir / 'result.json'), 'deps_command': deps_command,
            'deps_stdout_sha256': sha(stage / 'deps.stdout'), 'deps_stderr_sha256': sha(stage / 'deps.stderr')})
        print(json.dumps({'event': 'stage-started', 'index': index, 'module': name}), flush=True)
        result = run(command, R, env, stage)
        result.update(status='passed' if result['exit_code'] == 0 else 'failed', module=name, index=index,
             source=str(source), source_sha256=row['source_sha256'], source_snapshot=str(snapshot),
             inputs_sha256=sha(stage / 'inputs.json'), LEAN_PATH=plan['LEAN_PATH'], resolved_direct_imports=direct)
        save(stage / 'compiler-result.json', result)
        require(result['exit_code'] == 0, f'Strict compiler failed: {name}')
        exact(bound); exact(traces); check_locations(base_locations + published_locations)
        fresh = cohort(tmp, name)
        require(fresh[0]['exists'], f'Missing fresh primary: {name}')
        new_locations = []
        for loc in fresh:
            destination = main_out / Path(loc['path']).relative_to(tmp)
            require(not destination.exists(), f'Unexpected existing publication target: {destination}')
            if loc['exists']:
                temp = destination.with_name(destination.name + '.proof-publish-tmp')
                require(not temp.exists(), f'Stale publication temporary: {temp}')
                shutil.copyfile(loc['path'], temp); require(sha(temp) == loc['sha256'], 'Publication copy differs')
                os.replace(temp, destination)
            published_row = location(destination, name)
            require(published_row['exists'] == loc['exists'] and published_row.get('sha256') == loc.get('sha256'), 'Publication differs from fresh output')
            new_locations.append(published_row)
        result.update(fresh_output_locations=fresh, published_locations=new_locations, all_project_inputs_unchanged=True,
             all_source_and_metadata_pins_unchanged=True, full_lake_build_success=False, native_c_requested=False, editor_info_requested=False)
        save(stage / 'result.json', result)
        p = new_locations[0]
        artifact = {'module': name, 'source': str(source), 'source_sha256': row['source_sha256'],
                    'artifact': p['path'], 'artifact_sha256': p['sha256']}
        published[name] = artifact; published_locations += new_locations
        stages.append({'module': name, 'index': index, 'result': str(stage / 'result.json'),
                       'result_sha256': sha(stage / 'result.json'), 'source_sha256': row['source_sha256'],
                       'artifact': p['path'], 'artifact_sha256': p['sha256'], 'exit_code': result['exit_code']})
        print(json.dumps({'event': 'stage-passed', 'index': index, 'module': name, 'seconds': result['seconds']}), flush=True)
    exact(bound); exact(traces); exact(external['files']); check_locations(external['absent_sidecars'])
    check_locations(base_locations + published_locations)
    sidecars = [r for r in published_locations if not r['path'].endswith('.olean')]
    require(len(stages) == len(published) == 121 and len(sidecars) == 484, 'Incomplete direct build')
    save(B / 'owned-artifacts.json', list(published.values())); save(B / 'import-sidecars.json', sidecars)
    save(B / 'dependency-artifacts.json', base_artifacts); save(B / 'dependency-locations.json', base_locations)
    save(B / 'stages.json', stages)
    receipt = {'status': 'direct-proof-artifact-build-passed', 'build_mode': 'direct-lean-olean-only', 'exit_code': 0,
       'seconds': time.monotonic() - started, 'cwd': str(R), 'LEAN_PATH': plan['LEAN_PATH'],
       'lean': str(lean), 'lean_sha256': sha(lean), 'lake': str(lake), 'lake_sha256': sha(lake),
       'full_lake_build_success': False, 'native_c_requested': False, 'editor_info_requested': False, 'owned_module_count': 121,
       'source_files': source_files, 'dependency_sources': dependency_sources, 'owned_artifacts': list(published.values()),
       'import_sidecars': sidecars, 'dependency_artifacts': base_artifacts, 'dependency_locations': base_locations, 'stages': stages,
       'inputs_sha256': sha(B / 'inputs.json'), 'all_bound_files_unchanged': True,
       'all_external_files_unchanged': True, 'preserved_sources_posthash_equal': True,
       'all_owned_artifacts_resolve_in_main_copy': True, 'installation_receipt': str(install), 'installation_receipt_sha256': sha(install),
       'adoption_receipt': str(Path(args.adoption).resolve()), 'adoption_receipt_sha256': sha(args.adoption),
       'prior_lake_result': str(prior_lake), 'prior_lake_result_sha256': sha(prior_lake),
       'prior_direct_result': str(prior_direct), 'prior_direct_result_sha256': sha(prior_direct),
       'baseline_result': str(baseline_dir / 'result.json'), 'baseline_result_sha256': sha(baseline_dir / 'result.json'),
       'archive_manifest': str(B / 'prior-owned-locations.json'), 'archive_manifest_sha256': sha(B / 'prior-owned-locations.json'),
       'owned_artifacts_sha256': sha(B / 'owned-artifacts.json'), 'import_sidecars_sha256': sha(B / 'import-sidecars.json'),
       'dependency_artifacts_sha256': sha(B / 'dependency-artifacts.json'), 'dependency_locations_sha256': sha(B / 'dependency-locations.json'),
       'stages_sha256': sha(B / 'stages.json'), 'original_written': False,
       'scope': 'All 121 main-copy owned proof artifacts freshly compiled with -o only; no requested editor-info or native C output; unsuccessful prior full-Lake and -o/-i attempts remain separately recorded.'}
    save(B / 'result.json', receipt)
    print(json.dumps({'status': receipt['status'], 'result_sha256': sha(B / 'result.json'), 'seconds': receipt['seconds']}), flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--review', type=Path, required=True)
    parser.add_argument('--adoption', type=Path, required=True)
    args = parser.parse_args()
    try:
        main(args)
    except BaseException as error:
        B = I / 'main-application/main-proof-build-no-ilean'
        if B.is_dir() and not (B / 'result.json').exists():
            save(B / 'result.json', {'status': 'failed', 'error': repr(error), 'helper_sha256': sha(__file__),
                  'full_lake_build_success': False, 'note': 'Every attempted stage and prior artifact archive is preserved; no successful direct cohort is claimed.'})
        raise
