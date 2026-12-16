"""Check the Mathlib-free entry point against this checkpoint's built artifacts.

This does not rebuild its imported modules. Their recorded strict builds and
axiom audits are linked from the foundations checkpoint.
"""
from pathlib import Path
import json
import os
import subprocess

F = Path(__file__).resolve().parent
record = json.loads((F / 'builds/NativeFoundations/0001/inputs.json').read_text())
env = dict(os.environ)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = record['LEAN_PATH']
compiler = Path(record['command'][0])
env['LEAN_SYSROOT'] = str(compiler.parent.parent)
raise SystemExit(subprocess.run(
    [str(compiler), '-DwarningAsError=true', '-R', str(F), str(F / 'NativeFoundations.lean')],
    cwd=F.parents[1], env=env).returncode)
