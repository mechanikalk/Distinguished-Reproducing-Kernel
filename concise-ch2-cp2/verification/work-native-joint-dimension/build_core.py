"""Strict compilation using the sealed geometric recovery import roots."""
import json
from pathlib import Path
import subprocess
import sys
X = Path(__file__).resolve().parent
W = X.parent / 'work-native-geometric-recovery'
inputs = json.loads((W / 'builds/NativeGeometricRecovery/0001/inputs.json').read_text())
cmd = [sys.executable, str(X / 'run_lean.py'), str(Path(sys.argv[1]).resolve())]
for folder in dict.fromkeys(inputs['LEAN_PATH'].split(':')):
    cmd.extend(['--extra-path', folder])
raise SystemExit(subprocess.run(cmd).returncode)
