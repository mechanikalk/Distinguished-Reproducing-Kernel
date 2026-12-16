"""Compile a source in the new native incidence calculus directory."""
import json
from pathlib import Path
import subprocess
import sys

Y = Path(__file__).resolve().parent
X = Y.parent / "work-native-incidence-relation"
inputs = json.loads((X / "builds/NativeRelationSolution/0001/inputs.json").read_text())
cmd = [sys.executable, str(Y / "run_lean.py"), str(Path(sys.argv[1]).resolve())]
for folder in dict.fromkeys(inputs["LEAN_PATH"].split(":")):
    cmd.extend(["--extra-path", folder])
raise SystemExit(subprocess.run(cmd).returncode)
