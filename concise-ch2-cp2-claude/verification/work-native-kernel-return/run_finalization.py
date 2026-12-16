"""Run the reviewed nine-step metadata workflow after both actual audits pass."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

N = Path(__file__).resolve().parent
R = N.parents[1]
W = N / 'mapping/workflow'
D = N / 'finalization-run'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
sequence_path = N / 'mapping/workflow-command-sequence.json'
assert sha(sequence_path) == '1d7bfbb396c237f66d7ed3860ab265bd8f41388025b262ab00dede0f21d0d44d'
sequence = read(sequence_path)
assert sequence['status'] == 'reviewed-command-sequence-not-executed'
assert len(sequence['steps']) == 9
assert sha(W / 'independent-review.json') == sequence['workflow_review_sha256']
assert sha(W / 'workflow-contract.json') == sequence['workflow_contract_sha256']
assert read(W / 'workflow-contract.json')['ready'] is True
for area, report_key, report_path in [
    ('main-audit', 'main_report_sha256', R / 'verification/concise-audit.json'),
    ('foundation-audit', 'foundation_report_sha256', R / 'verification/foundation-core-audit.json')]:
    result = read(N / area / 'result.json')
    assert result['status'] == 'passed' and result['exit_code'] == 0
    assert result['source_hashes_unchanged'] is True
    assert sha(report_path) == result[report_key]
    assert result['application_sha256'] == sha(N / 'application-result.json')
D.mkdir(exist_ok=True)
with (D / 'launch.json').open('x') as f:
    json.dump({'runner_pid': os.getpid(), 'sequence_sha256': sha(sequence_path),
               'runner_sha256': sha(Path(__file__)),
               'main_report_sha256': sha(R / 'verification/concise-audit.json'),
               'foundation_report_sha256': sha(R / 'verification/foundation-core-audit.json')}, f, indent=2)
rows = []
for i, step in enumerate(sequence['steps']):
    command = step['argv']
    assert step['step'] == i + 1 and step['cwd'] == str(R)
    assert command[0] == 'python3' and step['require_exit_code'] == 0
    output = Path(step['stdout_path'])
    assert output.resolve().is_relative_to((N / 'mapping/workflow-execution').resolve())
    assert not output.is_symlink()
    output.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    print(json.dumps({'step': i + 1, 'status': 'running', 'label': step['label']}), flush=True)
    with output.open('x') as log:
        proc = subprocess.run(command, cwd=R, stdout=log, stderr=subprocess.STDOUT)
    row = {'step': i + 1, 'command': command, 'exit_code': proc.returncode,
           'seconds': time.monotonic() - started, 'output': str(output.relative_to(R)),
           'output_sha256': sha(output)}
    rows.append(row)
    dump(D / f'step-{i + 1}.json', row)
    print(json.dumps({'step': i + 1, 'exit_code': proc.returncode, 'seconds': row['seconds']}), flush=True)
    if proc.returncode:
        dump(D / 'result.json', {'status': 'failed', 'rows': rows})
        print(output.read_text()[-5000:], flush=True)
        raise SystemExit(proc.returncode)
dump(D / 'result.json', {'status': 'passed', 'rows': rows, 'goal_status': 'active'})
print(json.dumps({'status': 'passed', 'steps': len(rows), 'goal_status': 'active'}), flush=True)
