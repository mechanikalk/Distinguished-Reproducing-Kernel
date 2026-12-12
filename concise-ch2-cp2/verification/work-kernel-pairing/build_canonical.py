"""Build newly canonicalized proof modules only in the private candidate tree."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib, json, os, subprocess, time

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
C = Q / 'canonical-candidate'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    prep = json.loads((Q / 'canonical-preparation.json').read_text())
    assert sha(R / 'verification/concise-audit.json') == prep['main_checkpoint_sha256']
    rows = {x['name']: x for x in prep['new_sources']}
    assert set(rows) == {'PairingRecovery', 'PairingMember', 'NoncompactPairing'}
    for row in rows.values():
        assert sha(R / row['target']) == row['target_sha256']
        assert sha(R / row['source']) == row['source_sha256']
    outputs = Q / 'canonical-build'
    outputs.mkdir(exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = (Q / 'CANONICAL_LEAN_PATH').read_text().strip()

    def build(name):
        source = C / 'Concise' / (name + '.lean')
        artifact = source.with_suffix('.olean')
        command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
                   '-DwarningAsError=true', '-o', str(artifact), 'Concise/' + name + '.lean']
        start = time.monotonic()
        p = subprocess.run(command, cwd=C, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        (outputs / (name + '.log')).write_text(p.stdout)
        result = {'name': name, 'exit_code': p.returncode, 'seconds': time.monotonic() - start,
                  'command': command, 'source_sha256': sha(source),
                  'artifact_sha256': sha(artifact) if p.returncode == 0 else None}
        (outputs / (name + '-result.json')).write_text(json.dumps(result, indent=2) + '\n')
        return result

    results = [build('PairingRecovery')]
    if results[0]['exit_code'] == 0:
        with ThreadPoolExecutor(max_workers=2) as pool:
            results.extend(pool.map(build, ['PairingMember', 'NoncompactPairing']))
    assert all(sha(R / x['target']) == x['target_sha256'] for x in rows.values())
    assert sha(R / 'verification/concise-audit.json') == prep['main_checkpoint_sha256']
    status = 'passed' if len(results) == 3 and all(x['exit_code'] == 0 for x in results) else 'failed'
    report = {'status': status, 'scope': 'Three new private canonical modules only; umbrella and final cohort pending.',
              'preparation_sha256': sha(Q / 'canonical-preparation.json'), 'results': results,
              'main_writes': False}
    (outputs / 'build-result.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': status, 'modules': len(results)}))
    if status != 'passed':
        raise SystemExit(1)


if __name__ == '__main__':
    main()
