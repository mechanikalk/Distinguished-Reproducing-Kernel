from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

root = Path.cwd()
logpath = Path('checks/finite-return-selection-make-check.log')
log = logpath.read_text()
reports = re.findall(r'^(checks/[^:]+): examples passed; (\d+) theorem reports checked; axioms: (.*)\.$', log, re.M)
assert len(reports) == 74
assert sum(int(n) for _, n, _ in reports) == 891
assert ('checks/FiniteReturnSelectionChecks.lean', '6', 'Classical.choice, Quot.sound, propext') in reports
build = re.search(r'Build completed successfully \((\d+) jobs\)\.', log)
assert build
assert 'Verified 76 imported files and all three publication checksums.' in log
assert 'Exact carried-anchor transport checks passed' in log
snapshot = json.loads(Path('tmp/finite-return-selection-source-hashes.json').read_text())
changed = [p for p, h in snapshot.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest() != h]
assert not changed, changed
final_sources = json.loads(Path('tmp/finite-return-selection-built-sources.json').read_text())
assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in final_sources.items())
subprocess.run(['git', 'diff', '--check', '--', 'v2'], cwd=root.parent, check=True)
paths = [
    'Drk/Papers/NoFreeParameters/FiniteReturnSelection.lean',
    'checks/FiniteReturnSelectionChecks.lean',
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
    'new_theorem_reports': 6,
    'allowed_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
    'baseline_commit': subprocess.check_output(['git', 'rev-parse', '--short', 'HEAD'], text=True).strip(),
    'new_theorems': [
        'unitary_of_unitary_power', 'unitary_of_finite_kernel_return',
        'quadratic_of_finite_kernel_return', 'dimension_two_of_finite_kernel_return',
        'higher_dimension_finite_local_defect', 'higher_dimension_finite_kernel_defect',
    ],
    'result': 'For every positive power of the same intrinsic single-pair skew commutator, exact canonical kernel return forces the quadratic Q^2=-I and dimension two. In every higher dimension every such positive power has a kernel defect arbitrarily close to the origin, for both signed branches.',
    'assumptions': 'The finite-return endpoint uses the canonical kernel of a power Q^r, r>0, where Q=A+trace(A)I and A=u v-adjoint-v u-adjoint. No one-step exactness, quadratic, trace balance, determinant-one, covariance, or nonzero-generator premise. The dimension endpoint retains n=m+2.',
    'scope': {
        'same_actual_successor_preserved': True,
        'core_datum_changed': False,
        'universal_selection_proved': False,
        'actual_block_identification_from_full_datum_proved': False,
        'new_quadratic_assumption': False,
        'one_step_kernel_return_assumed': False,
        'intermediate_kernel_exactness_assumed': False,
        'all_positive_integer_powers_covered': True,
        'all_intrinsic_pairs_covered': True,
        'compact_and_noncompact_branches_retained': True,
        'dimension_scope': 'n=m+2; this algebraic theorem does not exclude dimension one.',
        'open_target': 'Calculate the actual finite action on generated sections and the produced kernel along an admitted history as transport by the same intrinsic Q^r, retaining prescribed line and frame transport.',
    },
    'source_verification': '76 imported files and all three publication checksums',
    'frozen_source_files_checked': len(snapshot),
    'frozen_source_changes': changed,
    'exact_checks': [line for line in log.splitlines() if line.startswith('Exact ') and 'passed' in line],
    'sha256': {p: hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in paths},
}
Path('checks/finite-return-selection-verification.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: record[k] for k in ['exit_code', 'build_jobs', 'check_files', 'dependency_reports', 'new_theorem_reports', 'frozen_source_files_checked']}, indent=2))
