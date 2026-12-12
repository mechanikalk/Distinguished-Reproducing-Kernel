"""Rebuild root prerequisites after suppressing an unused generated core axiom dependency."""
from pathlib import Path
import json, subprocess, sys

Y = Path(__file__).resolve().parent
R = Y.parents[1]
D = Y / 'injectivity-rebuild'
D.mkdir()
order = [('NativeEqualityProblemCore', 'problem-core-build-3'),
         ('NativeEqualityProblemSemantics', 'problem-semantics-build-3'),
         ('NativeKernelReturnProblemCore', 'kernel-problem-core-build-3'),
         ('NativeKernelReturnProblemMeaning', 'kernel-problem-meaning-build-4'),
         ('NativeEqualityProblemInterpretation', 'problem-interpretation-build-3'),
         ('NativeFrameKernelCore', 'frame-core-build-4')]
rows = []
for module, attempt in order:
    with (D / (module + '.log')).open('w') as log:
        proc = subprocess.run([sys.executable, '-u', str(Y / 'build_private.py'), module, attempt],
                              cwd=R, stdout=log, stderr=subprocess.STDOUT)
    row = {'module': module, 'attempt': attempt, 'exit_code': proc.returncode}
    rows.append(row)
    print(json.dumps(row), flush=True)
    if proc.returncode:
        print((D / (module + '.log')).read_text()[-6500:], flush=True)
        break
passed = len(rows) == len(order) and all(r['exit_code'] == 0 for r in rows)
(D / 'result.json').write_text(json.dumps({'status': 'passed' if passed else 'failed', 'rows': rows}, indent=2) + '\n')
raise SystemExit(0 if passed else 1)
