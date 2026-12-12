"""Strict core build with the explicit search paths of recorded prerequisite builds."""
from pathlib import Path
import json,subprocess,sys
T=Path(__file__).resolve().parent;R=T.parents[1]
inputs=[R/'verification/work-native-scalar-identification/builds/NativeScalarIdentification/0002/inputs.json',
 T/'positive-rules/builds/conclusions-1/inputs.json',
 T/'inverse-certificates/builds/conclusions-2/inputs.json',
 T/'noncompact-sections/builds/NativeHyperbolicKernelPositive/0001/inputs.json']
dirs=[]
for p in inputs:
 for d in json.loads(p.read_text())['LEAN_PATH'].split(':'):
  if d not in dirs and '/.lake/packages/' not in d:dirs.append(d)
cmd=['python3',str(T/'run_lean.py'),str(Path(sys.argv[1]).resolve())]
for d in dirs:cmd.extend(['--extra-path',d])
raise SystemExit(subprocess.run(cmd).returncode)
