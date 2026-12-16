"""Verify recorded source/artifact pins, then recheck the import-only entrypoint."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

D = Path(__file__).resolve().parent
R = D.parents[1]
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
report = json.loads((D / 'checkpoint.json').read_text())
for row in report['modules']:
    for name in ['source', 'artifact', 'build_result']:
        assert sha(row[name]) == row[name + '_sha256'], row[name]
imports = json.loads((D / 'phase-history-axioms-and-imports.json').read_text())
assert not any(n.startswith(('Mathlib', 'Drk')) for n in imports['actual_imports'])
entry = next(row for row in report['modules'] if row['module'] == 'NativeScalarIdentification')
build = json.loads(Path(entry['build_result']).read_text())
env = dict(os.environ)
env.pop('LEAN_SRC_PATH', None)
env.update(LEAN_PATH=build['LEAN_PATH'], LEAN_SYSROOT=str(L))
assert sha(L / 'bin/lean') == report['compiler_sha256']
command = [str(L / 'bin/lean'), '-DwarningAsError=true', '-R', str(D), entry['source']]
subprocess.run(command, cwd=R, env=env, check=True)
print('PASS: recorded sources/artifacts and Mathlib-free entrypoint checked; imported modules reused.')
