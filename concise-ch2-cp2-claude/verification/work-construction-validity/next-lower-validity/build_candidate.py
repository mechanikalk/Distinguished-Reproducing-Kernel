from pathlib import Path
import hashlib, json, os, subprocess, time

D = Path(__file__).resolve().parent
C = D / 'candidate'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
plan = json.loads((D / 'build-plan.json').read_text())
sources = {str(p.relative_to(C)): sha(p) for p in sorted(C.rglob('*.lean'))}
env = dict(os.environ, LEAN_PATH=(D / 'LEAN_PATH').read_text().strip(), LEAN_NUM_THREADS='1')
rows = []
modules = plan['affected_topological'] + ['Concise']
for index, module in enumerate(modules):
    rel = module.replace('.', '/') + '.lean'
    source = C / rel
    assert sha(source) == sources[rel]
    artifact = source.with_suffix('.olean')
    command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
               '-DwarningAsError=true', '-R', str(C), '-o', str(artifact), str(source)]
    start = time.monotonic()
    with (D / (module + '.log')).open('w') as log:
        result = subprocess.run(command, cwd=C, env=env, stdout=log, stderr=subprocess.STDOUT)
    row = {'module': module, 'returncode': result.returncode,
           'elapsed_seconds': time.monotonic()-start, 'source_sha256': sha(source),
           'artifact_sha256': sha(artifact) if result.returncode == 0 else None}
    rows.append(row)
    assert all(sha(C / name) == digest for name, digest in sources.items())
    (D / 'build-progress.json').write_text(json.dumps({'sources': sources, 'rows': rows}, indent=2)+'\n')
    print(f'{index+1}/{len(modules)} {module} returncode={result.returncode}', flush=True)
    if result.returncode:
        print((D / (module + '.log')).read_text()[-4000:], flush=True)
        raise SystemExit(result.returncode)
(D / 'build-result.json').write_text(json.dumps({'status': 'passed', 'rows': rows,
    'sources_unchanged': sources, 'scope': 'All58 affected proof modules and the existing umbrella strictly recompiled in this private candidate only.'}, indent=2)+'\n')
