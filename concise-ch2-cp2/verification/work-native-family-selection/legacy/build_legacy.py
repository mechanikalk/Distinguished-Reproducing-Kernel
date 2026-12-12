"""Strict builds for the measure comparison, separate from native selection."""
import json
from pathlib import Path
import subprocess
import sys

P = Path(__file__).resolve().parent
Y = P.parent
X = Y.parent / "work-native-joint-dimension"
W = Y.parent / "work-native-geometric-recovery"
native = json.loads((X / "builds/NativeJointObservation/0002/inputs.json").read_text())
legacy = json.loads((W / "selection-bridge/builds/NativeSelectedHistory/0001/inputs.json").read_text())
paths = [str(Y), str(X), str(W), str(W / "chart-comparison")]
for record in (native, legacy):
    paths.extend(record["LEAN_PATH"].split(":"))
cmd = [sys.executable, str(Y / "run_lean.py"), str(Path(sys.argv[1]).resolve())]
for folder in dict.fromkeys(paths):
    cmd.extend(["--extra-path", folder])
raise SystemExit(subprocess.run(cmd).returncode)
