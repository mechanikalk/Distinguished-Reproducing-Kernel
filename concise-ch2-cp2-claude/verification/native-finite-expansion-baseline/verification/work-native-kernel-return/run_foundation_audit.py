"""Run one durable isolated foundation audit after guarded application to the separate copy."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
D = Q / 'foundation-audit'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def dump(p, obj):
    p.write_text(json.dumps(obj, indent=2) + '\n')


def main():
    application = json.loads((Q / 'application-result.json').read_text())
    assert application['status'] == 'applied-awaiting-fresh-main-audit'
    assert application['source_count'] == 155
    for name, digest in application['source_sha256'].items():
        assert sha(R / name) == digest, name
    assert sha(R / 'scripts/check_foundation_core.py') == application['foundation_checker_sha256']
    D.mkdir(exist_ok=True)
    # Exclusive creation prevents duplicate foundation-audit launches.
    with (D / 'launch.json').open('x') as marker:
        json.dump({'status': 'launching', 'runner_pid': os.getpid(),
                   'application_sha256': sha(Q / 'application-result.json'),
                   'foundation_checker_sha256': application['foundation_checker_sha256']}, marker, indent=2)
    command = [sys.executable, '-u', 'scripts/check_foundation_core.py']
    started = time.monotonic()
    with (D / 'stdout.log').open('x') as log:
        process = subprocess.Popen(command, cwd=R, stdout=log, stderr=subprocess.STDOUT)
        dump(D / 'process.json', {'pid': process.pid, 'command': command,
                                  'runner_pid': os.getpid(), 'status': 'running'})
        print(json.dumps({'status': 'running', 'pid': process.pid}), flush=True)
        code = process.wait()
    unchanged = sha(R / 'scripts/check_foundation_core.py') == application['foundation_checker_sha256'] and all(sha(R / name) == digest
                    for name, digest in application['source_sha256'].items())
    result = {'status': 'passed' if code == 0 and unchanged else 'failed',
              'exit_code': code, 'seconds': time.monotonic() - started,
              'source_hashes_unchanged': unchanged,
              'application_sha256': sha(Q / 'application-result.json'),
              'foundation_checker_sha256': sha(R / 'scripts/check_foundation_core.py'),
              'foundation_report_sha256': sha(R / 'verification/foundation-core-audit.json')}
    dump(D / 'result.json', result)
    print(json.dumps(result), flush=True)
    sys.exit(0 if result['status'] == 'passed' else 1)


if __name__ == '__main__':
    main()
