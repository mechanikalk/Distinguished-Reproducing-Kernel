#!/usr/bin/env python3
"""Strict, resumable compilation of an explicitly hashed topological Lean plan.

All writes stay below this script's runs directory. Generated sources are read
only. Reuse means a successful result whose source, dependency artifacts,
external import catalog, toolchain, output artifacts and logs still match.
"""
from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
RUNS = HERE / 'runs'
PROJECT = HERE.parents[2]
DEFAULT_LEAN = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean')
SCHEMA = 1


class BuildError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise BuildError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp')
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    temporary.replace(path)


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def valid_part(part):
    return bool(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_\']*', part))


def module_path(module, suffix):
    require(module and all(valid_part(p) for p in module.split('.')), f'Invalid module name: {module!r}')
    return Path(*module.split('.')).with_suffix(suffix)


def load_plan(path):
    path = Path(path).resolve()
    plan = read(path)
    require(plan.get('schema_version') == SCHEMA, 'Unsupported plan schema_version')
    root = Path(plan['generated_root']).resolve()
    require(root.is_relative_to(PROJECT), f'Generated root must be inside separate copy: {root}')
    if 'emission_source' in plan:
        emitter = Path(plan['emission_source']).resolve()
        require(emitter.is_relative_to(PROJECT) and emitter.is_file(), 'Missing/outside emitter source')
        require(sha(emitter) == plan['emission_source_sha256'], 'Emitter source changed since plan emission')
    if 'original_literal' in plan:
        literal = plan['original_literal']
        source = Path(literal['source']).resolve()
        require(source.is_relative_to(PROJECT) and source.is_file(), 'Missing/outside original literal source')
        require(sha(source) == literal['source_sha256'], 'Original literal source pin mismatch')
        require(source.with_suffix('.olean').is_file() and
                sha(source.with_suffix('.olean')) == literal['artifact_sha256'],
                'Original literal artifact pin mismatch')
    raw = plan.get('modules', []) + plan.get('stages', [])
    require(raw, 'Plan has no modules or stages')
    ids, names, stages = {}, {}, []
    for item in raw:
        require(isinstance(item, dict), 'Every stage must be an object')
        stage = dict(item)
        name, stage_id = stage['module'], str(stage['id'])
        require(valid_part(stage_id) or stage_id.isdecimal(), f'Invalid stage id: {stage_id!r}')
        require(stage_id not in ids and name not in names, 'Duplicate stage id or module')
        rel = Path(stage['source'])
        require(not rel.is_absolute() and '..' not in rel.parts, 'Source must be a contained relative path')
        require(rel == module_path(name, '.lean'), f'Source path does not match module name: {name}')
        source = (root / rel).resolve()
        require(source.is_relative_to(root) and source.is_file(), f'Missing/outside source: {source}')
        require(sha(source) == stage['source_sha256'], f'Generated source hash mismatch: {name}')
        require(not re.search(r'\bnative_decide\b', source.read_text()), f'native_decide forbidden: {name}')
        deps = []
        for value in stage.get('dependencies', []):
            dep = ids.get(str(value)) or names.get(str(value))
            require(dep is not None, f'Unknown or non-topological dependency {value!r} for {name}')
            deps.append(dep['module'])
        require(len(deps) == len(set(deps)), f'Duplicate dependencies: {name}')
        stage.update({'id': stage_id, 'source': str(rel), 'source_path': str(source), 'dependencies': deps,
                      'kind': stage.get('kind', 'chunk')})
        require(stage['kind'] in {'chunk', 'identity', 'closed_acceptance', 'validation', 'demo'},
                f'Unknown stage kind: {stage["kind"]}')
        stages.append(stage)
        ids[stage_id] = names[name] = stage
    return path, plan, root, stages


def artifact_catalog(roots):
    """Exact reviewed actual external imports; includes all four sidecars.

    Catalog selection is narrower than all modules visible under Mathlib, while
    every planned direct import is still checked by the unchanged stage engine.
    Existing external artifact hashes fix their transitive import metadata.
    """
    catalog_path = HERE / 'external-catalog.json'
    catalog = read(catalog_path)
    for p in catalog['absent_sidecars']:
        require(not Path(p).exists(), f'Previously absent external sidecar appeared: {p}')
    for p, expected in catalog['files'].items():
        path = Path(p)
        require(any(path.is_relative_to(root) for root in roots), f'Catalog file outside external roots: {p}')
        require(path.is_file() and sha(path) == expected, f'External catalog pin changed: {p}')
    return dict(catalog['files'])


def exact_files(files):
    for p in read(HERE / 'external-catalog.json')['absent_sidecars']:
        require(not Path(p).exists(), f'Previously absent external sidecar appeared: {p}')
    changed = [p for p, h in files.items() if not Path(p).is_file() or sha(p) != h]
    require(not changed, 'Bound input changed: ' + ', '.join(changed[:5]))


def configure(args, generated_root):
    lean = Path(args.lean).resolve()
    require(lean.is_file(), f'Lean executable missing: {lean}')
    prefix = Path(subprocess.check_output([str(lean), '--print-prefix'], text=True).strip()).resolve()
    stdlib = Path(subprocess.check_output([str(lean), '--print-libdir'], text=True).strip()).resolve()
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    require('version 4.29.1,' in version and 'f72c35b3f637c8c6571d353742168ab66cc22c00' in version,
            'Unexpected Lean toolchain: ' + version)
    roots = []
    for value in Path(args.lean_path_file).read_text().strip().split(':') + [str(stdlib)]:
        if not value:
            continue
        p = Path(value).resolve()
        if p == generated_root:
            continue
        require(p.is_dir(), f'Missing import root: {p}')
        require(p.is_relative_to(PROJECT) or p.is_relative_to(prefix), f'Import root outside copy/toolchain: {p}')
        if p not in roots:
            roots.append(p)
    require(roots, 'No external import roots')
    tool_files = {str(lean): sha(lean)}
    for p in [HERE / 'external-catalog.json', HERE / 'upstream-runner.py', HERE / 'adapter-provenance.json']:
        tool_files[str(p)] = sha(p)
    adapted_plan = read(args.plan)
    for source, origin in adapted_plan['source_origins'].items():
        require(sha(source) == origin['sha256'], f'Flattened source changed: {source}')
        require(sha(origin['candidate_source']) == origin['sha256'], f'Candidate source changed: {origin["candidate_source"]}')
        tool_files[origin['candidate_source']] = origin['sha256']
    for p in [Path(args.plan), HERE.parent / 'build-plan.json', HERE.parent / 'root-build-plan-review.json',
              HERE.parent / 'prepare_strict_build.py', HERE.parent / 'import-manifest.json']:
        tool_files[str(p.resolve())] = sha(p)
    for p in sorted((prefix / 'lib').rglob('*')):
        if p.is_file() and not p.is_symlink() and p.suffix in {'.dylib', '.so'}:
            tool_files[str(p)] = sha(p)
    common = {'schema_version': SCHEMA, 'version': version, 'lean': str(lean),
              'prefix': str(prefix), 'import_roots': [str(p) for p in roots],
              'toolchain_files': tool_files, 'import_files': artifact_catalog(roots),
              'flags': ['-DwarningAsError=true'], 'runner_sha256': sha(Path(__file__).resolve())}
    return lean, roots, common


def next_number(directory):
    directory.mkdir(parents=True, exist_ok=True)
    return 1 + max((int(p.name) for p in directory.iterdir() if p.name.isdigit()), default=0)


def result_artifacts(result, published_root):
    require(result.get('status') == 'passed' and result.get('exit_code') == 0,
            'Only successful strict results can be reused')
    outputs = result.get('published_artifacts', {})
    require(outputs, 'Successful result has no artifacts')
    for p, h in outputs.items():
        path = Path(p)
        require(path.is_relative_to(published_root), 'Result points outside published artifact root')
        require(path.is_file() and sha(path) == h, f'Stale or missing published artifact: {p}')
    return outputs


def dependency_artifacts(stage, state, published_root):
    files = {}
    for dep in stage['dependencies']:
        require(dep in state, f'Dependency not successfully processed: {dep}')
        record = state[dep]
        require(Path(record['result']).is_file() and sha(record['result']) == record['result_sha256'],
                f'Dependency result changed: {dep}')
        result = read(record['result'])
        files.update(result_artifacts(result, published_root))
    return files


def direct_dependencies(lean, source, env, stage, published_root, common, attempt):
    command = [str(lean), '--deps', str(source)]
    probe = subprocess.run(command, env=env, cwd=attempt, text=True, capture_output=True)
    (attempt / 'deps.stdout').write_text(probe.stdout)
    (attempt / 'deps.stderr').write_text(probe.stderr)
    require(probe.returncode == 0, f'Dependency resolution failed: {stage["module"]}')
    paths = [Path(line.strip()).resolve() for line in probe.stdout.splitlines() if line.strip()]
    planned = set()
    for p in paths:
        require(p.is_file(), f'Dependency output is not an artifact path: {p}')
        if p.is_relative_to(published_root):
            planned.add('.'.join(p.relative_to(published_root).with_suffix('').parts))
        else:
            require(str(p) in common['import_files'], f'Unbound direct import artifact: {p}')
    require(planned == set(stage['dependencies']),
            f'Declared dependencies differ from actual imports for {stage["module"]}: {sorted(planned)}')
    return {str(p): sha(p) for p in paths}


def process_stage(stage, args, run, state, common, lean, roots, invocation, events):
    name = stage['module']
    pub = run / 'artifacts'
    source = Path(stage['source_path'])
    require(sha(source) == stage['source_sha256'], f'Source changed before stage: {name}')
    deps = dependency_artifacts(stage, state, pub)
    key_data = {'schema_version': SCHEMA, 'module': name, 'kind': stage['kind'],
                'source_sha256': stage['source_sha256'], 'dependencies': stage['dependencies'],
                'dependency_artifacts': deps, 'common_inputs_sha256': digest(common)}
    key = digest(key_data)
    previous = state.get(name)
    if previous is not None:
        result_path = Path(previous['result'])
        require(result_path.is_file() and sha(result_path) == previous['result_sha256'],
                f'Prior result changed: {name}')
        result = read(result_path)
        if result.get('status') == 'passed':
            require(args.resume, f'Existing successful stage requires --resume: {name}')
            require(result.get('input_key') == key, f'Stale successful stage; use a new run: {name}')
            require(sha(result_path.parent / 'source-root' / stage['source']) == stage['source_sha256'],
                    f'Prior source snapshot changed: {name}')
            require(sha(result_path.parent / 'inputs.json') == result['inputs_sha256'],
                    f'Prior inputs record changed: {name}')
            old_inputs = read(result_path.parent / 'inputs.json')
            require(Path(old_inputs['common_inputs']).is_file() and
                    digest(read(old_inputs['common_inputs'])) == old_inputs['common_inputs_sha256'] == digest(common),
                    f'Prior external input catalog changed: {name}')
            require(sha(result_path.parent / 'output.log') == result['output_log_sha256'],
                    f'Prior output log changed: {name}')
            result_artifacts(result, pub)
            exact_files(deps)
            event = {'event': 'reused', 'module': name, 'result': str(result_path), 'input_key': key}
            events.append(event)
            print(json.dumps(event), flush=True)
            return
        require(args.resume and args.retry_failed, f'Prior failed/interrupted stage requires --resume --retry-failed: {name}')
    attempts = run / 'attempts' / stage['id']
    attempt = attempts / f'{next_number(attempts):04d}'
    attempt.mkdir()
    snapshot = attempt / 'source-root' / stage['source']
    snapshot.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, snapshot)
    require(sha(snapshot) == stage['source_sha256'], f'Source snapshot mismatch: {name}')
    output = attempt / 'artifacts' / module_path(name, '.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env['LEAN_PATH'] = ':'.join([str(pub)] + [str(p) for p in roots])
    env['LEAN_SYSROOT'] = common['prefix']
    command = [str(lean)] + common['flags'] + ['-R', str(attempt / 'source-root'), '-o', str(output), str(snapshot)]
    inputs = {'input_key': key, 'key_data': key_data, 'stage': stage, 'common_inputs': str(invocation / 'external-inputs.json'),
              'common_inputs_sha256': digest(common), 'source_origin': str(source), 'source_snapshot': str(snapshot),
              'source_sha256': stage['source_sha256'], 'dependency_artifacts': deps,
              'command': command, 'LEAN_PATH': env['LEAN_PATH'], 'LEAN_SYSROOT': env['LEAN_SYSROOT']}
    write(attempt / 'stage.json', stage)
    write(attempt / 'inputs.json', inputs)
    started = time.monotonic()
    result = {'status': 'failed', 'module': name, 'kind': stage['kind'], 'input_key': key,
              'exit_code': None, 'started_at': utc(), 'source_sha256': stage['source_sha256']}
    process = None
    try:
        direct = direct_dependencies(lean, snapshot, env, stage, pub, common, attempt)
        inputs['resolved_direct_import_artifacts'] = direct
        write(attempt / 'inputs.json', inputs)
        exact_files(deps)
        with (attempt / 'output.log').open('x') as log:
            process = subprocess.Popen(command, env=env, cwd=attempt, stdout=log, stderr=subprocess.STDOUT)
            write(attempt / 'process.json', {'pid': process.pid, 'command': command, 'started_at': utc()})
            print(json.dumps({'event': 'started', 'module': name, 'pid': process.pid, 'attempt': str(attempt)}), flush=True)
            result['exit_code'] = process.wait()
        require(result['exit_code'] == 0, f'Lean failed: {name} (exit {result["exit_code"]})')
        require(output.is_file(), f'Lean returned success without olean: {name}')
        exact_files(deps)
        exact_files(common['toolchain_files'])
        exact_files(common['import_files'])
        require(sha(source) == sha(snapshot) == stage['source_sha256'], f'Source changed during stage: {name}')
        outputs = {}
        for artifact in sorted(output.parent.glob(output.name + '*')):
            require(artifact.is_file(), f'Unexpected artifact directory: {artifact}')
            target = pub / artifact.relative_to(attempt / 'artifacts')
            require(not target.exists(), f'Would overwrite pre-existing artifact: {target}')
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(artifact, target)
            require(sha(target) == sha(artifact), f'Published artifact mismatch: {target}')
            target.chmod(0o444)
            outputs[str(target)] = sha(target)
        result.update({'status': 'passed', 'published_artifacts': outputs,
                       'bound_source_and_import_artifacts_unchanged': True,
                       'direct_import_artifacts_bound': True})
    except BaseException as error:
        if process is not None and process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
            result['exit_code'] = process.returncode
        result['error'] = f'{type(error).__name__}: {error}'
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            result['status'] = 'interrupted'
        if not (attempt / 'output.log').exists():
            (attempt / 'output.log').write_text('')
    result.update({'finished_at': utc(), 'seconds': time.monotonic() - started,
                   'inputs_sha256': sha(attempt / 'inputs.json'), 'output_log_sha256': sha(attempt / 'output.log')})
    write(attempt / 'result.json', result)
    state[name] = {'result': str(attempt / 'result.json'), 'result_sha256': sha(attempt / 'result.json')}
    write(run / 'state.json', state)
    event = {'event': result['status'], 'module': name, 'seconds': result['seconds'],
             'result': str(attempt / 'result.json'), 'input_key': key}
    events.append(event)
    print(json.dumps(event), flush=True)
    require(result['status'] == 'passed', result.get('error', f'Stage failed: {name}'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['inspect', 'build'])
    parser.add_argument('--plan', required=True)
    parser.add_argument('--run-id')
    parser.add_argument('--lean', default=str(DEFAULT_LEAN))
    parser.add_argument('--lean-path-file')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--retry-failed', action='store_true')
    parser.add_argument('--stop-after', type=int)
    args = parser.parse_args()
    plan_path, plan, generated_root, stages = load_plan(args.plan)
    if args.action == 'inspect':
        print(json.dumps({'status': 'validated-plan-only', 'plan_sha256': sha(plan_path),
                          'generated_root': str(generated_root), 'stages': len(stages),
                          'source_bytes': sum(Path(s['source_path']).stat().st_size for s in stages),
                          'max_source_bytes': max(Path(s['source_path']).stat().st_size for s in stages),
                          'kinds': {k: sum(s['kind'] == k for s in stages) for k in sorted({s['kind'] for s in stages})},
                          'compiled': False}, indent=2))
        return
    require(args.run_id and valid_part(args.run_id), 'build requires a simple --run-id')
    require(args.lean_path_file, 'build requires --lean-path-file')
    require(not args.retry_failed or args.resume, '--retry-failed requires --resume')
    require(args.stop_after is None or args.stop_after > 0, '--stop-after must be positive')
    RUNS.mkdir(exist_ok=True)
    run = RUNS / args.run_id
    if run.exists():
        require(args.resume, 'Run already exists; use --resume or a new run id')
    else:
        require(not args.resume, 'Cannot resume a nonexistent run')
        run.mkdir()
    with (run / 'runner.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise BuildError('A runner already holds this run lock')
        (run / 'artifacts').mkdir(exist_ok=True)
        invocation = run / 'invocations' / f'{next_number(run / "invocations"):04d}'
        invocation.mkdir()
        shutil.copyfile(plan_path, invocation / 'plan.json')
        shutil.copyfile(Path(__file__).resolve(), invocation / 'runner.py')
        state = read(run / 'state.json') if (run / 'state.json').exists() else {}
        events, result = [], {'status': 'failed', 'started_at': utc(), 'plan_sha256': sha(plan_path)}
        try:
            lean, roots, common = configure(args, generated_root)
            if 'toolchain' in plan:
                require(Path(plan['toolchain']['executable']).resolve() == lean,
                        'Plan toolchain executable mismatch')
                require(plan['toolchain']['sha256'] == sha(lean), 'Plan toolchain hash mismatch')
            # Generated source directories never supply cached import artifacts.
            for stage in stages:
                for root in roots:
                    require(not (root / module_path(stage['module'], '.olean')).exists(),
                            f'Planned module shadows an external artifact: {stage["module"]} in {root}')
            write(invocation / 'external-inputs.json', common)
            write(invocation / 'configuration.json', vars(args))
            for index, stage in enumerate(stages):
                if args.stop_after is not None and index >= args.stop_after:
                    break
                process_stage(stage, args, run, state, common, lean, roots, invocation, events)
                write(invocation / 'events.json', events)
            exact_files(common['toolchain_files'])
            exact_files(common['import_files'])
            require(artifact_catalog(roots) == common['import_files'], 'Visible import catalog changed during invocation')
            result.update({'status': 'passed' if len(events) == len(stages) else 'stopped_after_requested_prefix',
                           'processed_stages': len(events), 'total_stages': len(stages),
                           'compiled_stages': sum(e['event'] == 'passed' for e in events),
                           'reused_stages': sum(e['event'] == 'reused' for e in events),
                           'all_visible_import_artifacts_bound_and_unchanged': True})
        except BaseException as error:
            result['error'] = f'{type(error).__name__}: {error}'
            if isinstance(error, (KeyboardInterrupt, SystemExit)):
                result['status'] = 'interrupted'
        result['finished_at'] = utc()
        write(invocation / 'events.json', events)
        write(invocation / 'result.json', result)
        print(json.dumps({'invocation': str(invocation), **result}), flush=True)
        require(result['status'] in {'passed', 'stopped_after_requested_prefix'}, result.get('error', 'Invocation failed'))


if __name__ == '__main__':
    try:
        main()
    except (BuildError, KeyError, ValueError, OSError) as error:
        print(json.dumps({'status': 'rejected', 'error': f'{type(error).__name__}: {error}'}), file=sys.stderr)
        sys.exit(1)
