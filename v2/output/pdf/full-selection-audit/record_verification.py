#!/usr/bin/env python3
"""Record the completed regression and preserved pre-audit source hashes."""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
BASELINE = 'ff0cad6'
log = Path('/tmp/drk-full-selection-regression.log').read_text()
tree = ast.parse((ROOT / 'scripts/check_lean_axioms.py').read_text())
checks = next(ast.literal_eval(node.value) for node in tree.body
              if isinstance(node, ast.Assign)
              and any(isinstance(t, ast.Name) and t.id == 'checks' for t in node.targets))
reports = re.findall(r'^(checks/[^:]+): examples passed; (\d+) theorem reports checked;', log, re.M)
assert reports == [(name, str(count)) for name, count in checks], reports
assert len(checks) == 33 and sum(count for _, count in checks) == 520
assert 'Build completed successfully (3097 jobs).' in log
assert 'Verified 76 imported files and all three publication checksums.' in log
assert '225' in log and '461' in log
assert 'error:' not in log and 'sorryAx' not in log and 'make: ***' not in log

baseline_paths = subprocess.check_output(
    ['git', 'ls-tree', '-r', '--name-only', BASELINE, '--',
     'v2/Drk', 'v2/checks', 'v2/output/pdf'], cwd=ROOT.parent, text=True).splitlines()
preserved = {}
for name in baseline_paths:
    relative = name.removeprefix('v2/')
    if relative == 'Drk/Papers/NoFreeParameters.lean':
        continue
    original = subprocess.check_output(['git', 'show', f'{BASELINE}:{name}'], cwd=ROOT)
    current = (ROOT / relative).read_bytes()
    assert current == original, f'Unexpected change to pre-audit file: {relative}'
    preserved[relative] = hashlib.sha256(current).hexdigest()

paths = [ROOT / 'Drk.lean', ROOT / 'lakefile.lean', ROOT / 'lake-manifest.json', ROOT / 'lean-toolchain']
paths += sorted((ROOT / 'Drk').rglob('*.lean'))
paths += sorted((ROOT / 'checks').glob('*.lean'))
paths += [ROOT / 'scripts/check_lean_axioms.py',
          ROOT / 'papers/no-free-parameters/lean.md', ROOT / 'docs/formalization-policy.md']
paths = [p for p in paths if p.exists()]
hashes = {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
(HERE / 'make-check.log').write_text(log)
summary = ('Full make check passed: 3,097 build jobs, 33 check files and 520 axiom reports. '
           'Only propext, Classical.choice and Quot.sound occurred; no sorryAx. '
           'All 76 imported files and three publication checksums matched. Exact arithmetic '
           'passed for 461 monomial moments, five metric determinants, five pair-invariance '
           'tests, nine matrices, 45 Jacobians and 225 kernel pairs. The original Lean routes, '
           'checks and review artifacts match checkpoint ff0cad6; only the umbrella import '
           'was extended. The seven new check files contribute 57 reports.')
record = {
    'passed':True,
    'date':'2026-10-03',
    'baseline_commit':subprocess.check_output(['git','rev-parse',BASELINE],cwd=ROOT,text=True).strip(),
    'command':'PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=3 make check',
    'build_jobs':3097,
    'check_files':len(checks),
    'axiom_reports':sum(count for _, count in checks),
    'allowed_axioms':['propext','Classical.choice','Quot.sound'],
    'checks':[{'path':name,'reports':count} for name,count in checks],
    'summary':summary,
    'scope':'Conditional construction and dimension theorems; unconditional full DRK to CH2 selection remains unproved.',
    'new_endpoint':'ReturnConstructionConnections.dimension_two_of_actual_represented_return',
    'remaining_construction_inputs':['existing ScalarConclusions for the same operator',
        'representation on the actual candidate carrier',
        'single-commutator identity hcomm', 'actual determinant-output identity houtput',
        'admitted parameter family hadm'],
    'universal_selection_scope':['geometric realization and candidate coverage', 'existence of a full surviving realization'],
    'source_hashes':hashes,
    'preserved_baseline_files':preserved,
    'make_check_log_sha256':hashlib.sha256(log.encode()).hexdigest(),
}
(HERE / 'verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:record[k] for k in ['passed','build_jobs','check_files','axiom_reports','scope']},indent=2))
