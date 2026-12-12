from pathlib import Path
import hashlib, json, os, subprocess, time

D = Path(__file__).resolve().parent
R = D.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
inputs = json.loads((D / 'inputs.json').read_text())

def verify():
    for key in ['old_artifacts', 'new_artifacts', 'old_candidate_sources', 'new_sources']:
        for rel, digest in inputs[key].items():
            assert sha(R / rel) == digest, (key, rel)

verify()
source = (D / 'Preservation.lean').read_text()
assert source.replace('run_cmd do', 'def preservationSyntax : CommandElabM Unit := do') == (D / 'PreservationSyntax.lean').read_text()
execution_inputs = {'source_sha256': sha(D / 'Preservation.lean'),
    'syntax_source_sha256': sha(D / 'PreservationSyntax.lean'),
    'inputs_sha256': sha(D / 'inputs.json'), 'contracts_sha256': sha(D / 'contracts.json'),
    'lean_path_sha256': sha(D / 'LEAN_PATH')}
(D / 'execution-inputs.json').write_text(json.dumps(execution_inputs, indent=2)+'\n')
env = dict(os.environ, LEAN_PATH=(D / 'LEAN_PATH').read_text().strip(), LEAN_NUM_THREADS='1')
for stage in ['PreservationSyntax', 'Preservation']:
    command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
        '-DwarningAsError=true', '-R', str(D), str(D / (stage + '.lean'))]
    start = time.monotonic()
    with (D / (stage + '.log')).open('w') as log:
        proc = subprocess.run(command, cwd=D, env=env, stdout=log, stderr=subprocess.STDOUT)
    verify()
    assert sha(D / 'Preservation.lean') == execution_inputs['source_sha256']
    assert sha(D / 'PreservationSyntax.lean') == execution_inputs['syntax_source_sha256']
    result = {'stage': stage, 'returncode': proc.returncode, 'elapsed_seconds': time.monotonic()-start,
        'command': command, 'all_bound_sources_and_artifacts_unchanged': True,
        'execution_inputs_sha256': sha(D / 'execution-inputs.json')}
    (D / (stage + '-result.json')).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result), flush=True)
    print((D / (stage + '.log')).read_text()[-3000:], flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
