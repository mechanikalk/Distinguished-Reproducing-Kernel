from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

root = Path.cwd()
logpath = Path('checks/hamiltonian-return-make-check.log')
log = logpath.read_text()
reports = re.findall(r'^(checks/[^:]+): examples passed; (\d+) theorem reports checked; axioms: (.*)\.$', log, re.M)
assert len(reports) == 73
assert sum(int(n) for _, n, _ in reports) == 885
assert ('checks/HamiltonianReturnChecks.lean', '10', 'Classical.choice, Quot.sound, propext') in reports
build = re.search(r'Build completed successfully \((\d+) jobs\)\.', log)
assert build
assert 'Verified 76 imported files and all three publication checksums.' in log
assert 'Exact carried-anchor transport checks passed' in log
snapshot = json.loads(Path('tmp/hamiltonian-return-source-hashes.json').read_text())
changed = [p for p, h in snapshot.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest() != h]
assert not changed, changed
final_sources = json.loads(Path('tmp/hamiltonian-return-built-sources.json').read_text())
assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in final_sources.items())
subprocess.run(['git', 'diff', '--check', '--', 'v2'], cwd=root.parent, check=True)
paths = [
    'Drk/Papers/NoFreeParameters/HamiltonianReturn.lean',
    'checks/HamiltonianReturnChecks.lean',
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
    'new_theorem_reports': 10,
    'allowed_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
    'baseline_commit': subprocess.check_output(['git', 'rev-parse', '--short', 'HEAD'], text=True).strip(),
    'new_theorems': [
        'hamiltonian_isHermitian', 'actual_exponential_formula',
        'actual_exponential_return', 'actual_exponential_cycle',
        'actual_hamiltonian_regenerated', 'actual_successor_content',
        'fullHamiltonian_isHermitian', 'full_exponential_formula',
        'actual_full_exponential_return', 'actual_full_exponential_cycle',
    ],
    'result': 'The derived H=(pi/2)iQ is Hermitian, exponentiates to the actual quarter return, and gives the two- and four-evaluation cycles. Its homogeneous lift diag(H,0) exponentiates to the existing full carrier. H regenerates with Q and represents the actual successor content through its existing inverse pullback.',
    'assumptions': 'Generic Hermitian lemma uses skewness; actual return endpoints use admission in the existing GlobalReturnSuccessor construction on either signed kernel branch. Quadratic is obtained from the already proved carried-frame calculation. H is a definition, not an additional state field or supplied operator.',
    'scope': {
        'same_actual_successor_preserved': True,
        'core_datum_changed': False,
        'universal_selection_proved': False,
        'independent_hamiltonian_input': False,
        'new_quadratic_assumption': False,
        'single_frequency_required_of_full_section_space': False,
        'compact_and_noncompact_branches_retained': True,
        'full_carrier_line_generator_zero': True,
        'full_carrier_line_return_identity': True,
        'time_convention': 'One evaluation is unit time; -iH=(pi/2)Q.',
    },
    'source_verification': '76 imported files and all three publication checksums',
    'frozen_source_files_checked': len(snapshot),
    'frozen_source_changes': changed,
    'exact_checks': [line for line in log.splitlines() if line.startswith('Exact ') and 'passed' in line],
    'sha256': {p: hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in paths},
}
Path('checks/hamiltonian-return-verification.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: record[k] for k in ['exit_code', 'build_jobs', 'check_files', 'dependency_reports', 'new_theorem_reports', 'frozen_source_files_checked']}, indent=2))
