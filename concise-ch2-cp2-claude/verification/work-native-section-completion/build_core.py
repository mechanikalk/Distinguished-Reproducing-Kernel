"""Build a new completion module against recorded, unchanged prerequisite imports."""
from pathlib import Path
import json,subprocess,sys
U=Path(__file__).resolve().parent;R=U.parents[1]
prior=R/'verification/work-native-positive-foundations/builds/NativePositiveFoundations/0001/inputs.json'
dirs=[str(U),*[str(U/p) for p in ['sections','kernel-radical','cauchy-scalars','cauchy-inverse','cauchy-positive','completed-geometry']]]
for d in json.loads(prior.read_text())['LEAN_PATH'].split(':'):
 if d not in dirs:dirs.append(d)
c=['python3',str(U/'run_lean.py'),str(Path(sys.argv[1]).resolve())]
for d in dirs:c.extend(['--extra-path',d])
raise SystemExit(subprocess.run(c).returncode)
