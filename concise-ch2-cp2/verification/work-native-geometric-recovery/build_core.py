"""Strict new builds against the current completed-section prerequisite cohort."""
from pathlib import Path
import json,subprocess,sys
V=Path(__file__).resolve().parent;R=V.parents[1]
p=R/'verification/work-native-complete-foundations/builds/NativeCompleteFoundations/0001/inputs.json'
dirs=[str(V),*[str(V/s) for s in ['section-completeness','section-symmetry','section-faithfulness','phase-recovery']]]
for d in json.loads(p.read_text())['LEAN_PATH'].split(':'):
 if d not in dirs:dirs.append(d)
c=['python3',str(V/'run_lean.py'),str(Path(sys.argv[1]).resolve())]
for d in dirs:c.extend(['--extra-path',d])
raise SystemExit(subprocess.run(c).returncode)
