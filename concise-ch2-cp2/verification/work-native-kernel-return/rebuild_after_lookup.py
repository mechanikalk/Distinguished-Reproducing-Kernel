"""Rebuild all dependent private proofs after the explicit lookup correction."""
from pathlib import Path
import json, subprocess, sys

Y = Path(__file__).resolve().parent
R = Y.parents[1]
D = Y / 'lookup-rebuild'
D.mkdir()
order = [('NativeEqualitySemantics', 'semantics-build-4'),
         ('NativeKernelReturnCore', 'kernel-core-build-2'),
         ('NativeKernelReturnMeaning', 'kernel-meaning-build-2'),
         ('NativeEqualityProblemSemantics', 'problem-semantics-build-2'),
         ('NativeKernelReturnProblemCore', 'kernel-problem-core-build-2'),
         ('NativeKernelReturnProblemMeaning', 'kernel-problem-meaning-build-3'),
         ('NativeEqualityProblemInterpretation', 'problem-interpretation-build-2'),
         ('NativeFrameKernelCore', 'frame-core-build-3')]
rows = []
for module, attempt in order:
    command = [sys.executable, '-u', str(Y / 'build_private.py'), module, attempt]
    with (D / (module + '.log')).open('w') as log:
        proc = subprocess.run(command, cwd=R, stdout=log, stderr=subprocess.STDOUT)
    row = {'module': module, 'attempt': attempt, 'exit_code': proc.returncode}
    rows.append(row)
    print(json.dumps(row), flush=True)
    if proc.returncode:
        print((D / (module + '.log')).read_text()[-6500:], flush=True)
        break
passed = len(rows) == len(order) and all(r['exit_code'] == 0 for r in rows)
(D / 'result.json').write_text(json.dumps({'status': 'passed' if passed else 'failed', 'rows': rows}, indent=2) + '\n')
raise SystemExit(0 if passed else 1)
