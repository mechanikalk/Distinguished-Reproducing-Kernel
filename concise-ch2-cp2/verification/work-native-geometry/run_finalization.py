"""Run the reviewed metadata workflow once, after both complete audits pass."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
W = Q / 'mapping/workflow'
D = Q / 'finalization-run'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')

sequence_path = W / 'execution-sequence.json'
assert sha(sequence_path) == '6a4fbe20e35ae9d9620b15881cb7d33d389be72cd48f70ba2d4fcaf8cce9ae50'
sequence = read(sequence_path)
assert sequence['ready'] is True and sequence['pending'] == []
assert sequence['cwd'] == str(R) and len(sequence['sequence']) == 9
assert sha(W / 'independent-review.json') == sequence['workflow_review_sha256']
assert sha(W / 'workflow-contract.json') == sequence['workflow_contract_sha256']
for area, report_key, report_path in [
    ('main-audit', 'main_report_sha256', R / 'verification/concise-audit.json'),
    ('foundation-audit', 'foundation_report_sha256', R / 'verification/foundation-core-audit.json')]:
    result = read(Q / area / 'result.json')
    assert result['status'] == 'passed' and result['exit_code'] == 0
    assert result['source_hashes_unchanged'] is True
    assert sha(report_path) == result[report_key]
    assert result['application_sha256'] == sha(Q / 'application-result.json')
D.mkdir(exist_ok=True)
with (D / 'launch.json').open('x') as f:
    json.dump({'runner_pid': os.getpid(), 'sequence_sha256': sha(sequence_path),
               'runner_sha256': sha(Path(__file__)),
               'main_report_sha256': sha(R / 'verification/concise-audit.json'),
               'foundation_report_sha256': sha(R / 'verification/foundation-core-audit.json')}, f, indent=2)
rows = []
for i, step in enumerate(sequence['sequence']):
    command = step['command']
    assert command[0] == 'python3'
    output = R / step['stdout']
    assert output.resolve().is_relative_to(W.resolve()) and not output.is_symlink()
    started = time.monotonic()
    print(json.dumps({'step': i + 1, 'status': 'running', 'command': command}), flush=True)
    with output.open('x') as log:
        proc = subprocess.run(command, cwd=R, stdout=log, stderr=subprocess.STDOUT)
    row = {'step': i + 1, 'command': command, 'exit_code': proc.returncode,
           'seconds': time.monotonic() - started,
           'output': step['stdout'], 'output_sha256': sha(output)}
    rows.append(row)
    dump(D / f'step-{i + 1}.json', row)
    print(json.dumps({'step': i + 1, 'exit_code': proc.returncode,
                      'seconds': row['seconds']}), flush=True)
    if proc.returncode:
        dump(D / 'result.json', {'status': 'failed', 'rows': rows})
        sys.exit(proc.returncode)
dump(D / 'result.json', {'status': 'passed', 'rows': rows, 'goal_status': 'active'})
print(json.dumps({'status': 'passed', 'steps': len(rows), 'goal_status': 'active'}), flush=True)
