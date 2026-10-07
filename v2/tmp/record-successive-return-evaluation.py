from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

root = Path.cwd()
logpath = Path('checks/successive-return-evaluation-make-check.log')
log = logpath.read_text()
reports = re.findall(r'^(checks/[^:]+): examples passed; (\d+) theorem reports checked; axioms: (.*)\.$', log, re.M)
assert len(reports) == 72
assert sum(int(n) for _, n, _ in reports) == 875
assert ('checks/SuccessiveReturnEvaluationChecks.lean', '7', 'Classical.choice, Quot.sound, propext') in reports
build = re.search(r'Build completed successfully \((\d+) jobs\)\.', log)
assert build
assert 'Verified 76 imported files and all three publication checksums.' in log
assert 'Exact carried-anchor transport checks passed' in log
snapshot = json.loads(Path('tmp/successive-return-evaluation-source-hashes.json').read_text())
changed = [p for p, h in snapshot.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest() != h]
assert not changed, changed
final_sources = json.loads(Path('tmp/successive-return-evaluation-built-sources.json').read_text())
assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in final_sources.items())
subprocess.run(['git', 'diff', '--check', '--', 'v2'], cwd=root.parent, check=True)
paths = [
    'Drk/Papers/NoFreeParameters/SuccessiveReturnEvaluation.lean',
    'checks/SuccessiveReturnEvaluationChecks.lean',
    'Drk/Papers/NoFreeParameters.lean',
    'scripts/check_lean_axioms.py',
    'papers/no-free-parameters/lean.md',
    str(logpath),
]
record = {
    'verified_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'command': 'PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check',
    'exit_code': 0,
    'build_jobs': int(build.group(1)),
    'check_files': len(reports),
    'dependency_reports': sum(int(n) for _, n, _ in reports),
    'new_theorem_reports': 7,
    'allowed_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
    'baseline_commit': subprocess.check_output(['git', 'rev-parse', '--short', 'HEAD'], text=True).strip(),
    'new_theorems': [
        'actual_successor_frame', 'actual_two_return_matrix',
        'actual_two_full_carrier', 'actual_two_kernel_formula',
        'actual_two_successors', 'actual_two_content', 'actual_four_successors',
    ],
    'result': 'Two actual successor evaluations yield the same carried kernel and phase, negative original direction, and content f(-z). The full homogeneous carrier is diag(-I2,1); four evaluations return the whole stored state.',
    'assumptions': 'Admission in the existing GlobalReturnSuccessor construction, on either compact or noncompact branch. Quadratic derived from that state\'s existing carried frame; no independent seed norm or return formula premise added. Raw recursive kernel formula holds before admission.',
    'scope': {
        'same_actual_successor_iterated': True,
        'first_produced_kernel_used_by_second_evaluation': True,
        'same_generator_regenerated': True,
        'core_datum_changed': False,
        'universal_selection_proved': False,
        'universal_finite_cycle_claimed': False,
        'quadratic_assumed_as_new_input': False,
        'kernel_exact_at_each_event_in_this_constructor': True,
        'second_whole_state_differs_regression': True,
        'full_carrier_antipodal_only_on_tangent_block': True,
    },
    'source_verification': '76 imported files and all three publication checksums',
    'frozen_source_files_checked': len(snapshot),
    'frozen_source_changes': changed,
    'exact_checks': [line for line in log.splitlines() if line.startswith('Exact ') and 'passed' in line],
    'sha256': {p: hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in paths},
}
Path('checks/successive-return-evaluation-verification.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: record[k] for k in ['exit_code', 'build_jobs', 'check_files', 'dependency_reports', 'new_theorem_reports', 'frozen_source_files_checked']}, indent=2))
