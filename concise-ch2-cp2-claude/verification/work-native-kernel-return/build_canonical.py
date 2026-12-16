"""Strictly build the fifteen canonical additions and umbrella; preserve all inputs."""
from pathlib import Path
import hashlib, json, os, subprocess, time

N = Path(__file__).resolve().parent
R = N.parents[1]
C = N / 'canonical-candidate'
D = N / 'canonical-build'
D.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
cohort = json.loads((N / 'canonical-source-cohort.json').read_text())
prep = json.loads((N / 'canonical-preparation.json').read_text())
pins = {str(p.relative_to(R)): sha(p) for p in [Path(__file__), N / 'canonical-source-cohort.json',
        N / 'canonical-preparation.json', N / 'CANONICAL_LEAN_PATH']}
dump(D / 'inputs.json', {'files': pins, 'canonical_sources': cohort['sources'],
                       'main140_sources': prep['seed140_source_sha256']})
results = []
for mod in cohort['new_modules'] + ['Concise']:
    source = C / (mod.replace('.', '/') + '.lean')
    command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
               '-DwarningAsError=true', '-R', str(C), '-o', str(source.with_suffix('.olean')), str(source)]
    start = time.monotonic()
    with (D / (source.stem + '.log')).open('w') as log:
        proc = subprocess.run(command, cwd=C, env=dict(os.environ,
            LEAN_PATH=(N / 'CANONICAL_LEAN_PATH').read_text().strip()), stdout=log, stderr=subprocess.STDOUT)
    result = {'module': mod, 'exit_code': proc.returncode, 'seconds': time.monotonic() - start,
              'command': command, 'source_sha256': sha(source)}
    if proc.returncode == 0:
        result['artifact_sha256'] = sha(source.with_suffix('.olean'))
    dump(D / (source.stem + '-result.json'), result)
    print(json.dumps(result), flush=True)
    results.append(result)
    if proc.returncode:
        print((D / (source.stem + '.log')).read_text(), flush=True)
        break
unchanged = (all(sha(C / p) == h for p, h in cohort['sources'].items())
             and all(sha(R / p) == h for p, h in prep['seed140_source_sha256'].items())
             and all(sha(R / p) == h for p, h in pins.items()))
passed = len(results) == 16 and all(x['exit_code'] == 0 for x in results) and unchanged
final = {'status': 'passed-private-canonical155-strict-build' if passed else 'failed',
         'all155sources_and_main140sources_unchanged': unchanged,
         'inputs_sha256': sha(D / 'inputs.json'), 'results': results}
dump(D / 'result.json', final)
print(json.dumps({'status': final['status'], 'unchanged': unchanged}), flush=True)
raise SystemExit(0 if passed else 1)
