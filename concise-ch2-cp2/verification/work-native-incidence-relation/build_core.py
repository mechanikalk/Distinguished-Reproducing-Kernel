"""Compile a source in the new native incidence relation directory."""
import json
from pathlib import Path
import subprocess
import sys

Y = Path(__file__).resolve().parent
X = Y.parent / "work-native-family-selection"
inputs = json.loads((X / "builds/NativeIncidenceSolution/0001/inputs.json").read_text())
cmd = [sys.executable, str(Y / "run_lean.py"), str(Path(sys.argv[1]).resolve())]
for folder in dict.fromkeys(inputs["LEAN_PATH"].split(":")):
    cmd.extend(["--extra-path", folder])
raise SystemExit(subprocess.run(cmd).returncode)
