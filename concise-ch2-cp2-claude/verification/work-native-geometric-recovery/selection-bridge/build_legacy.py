from pathlib import Path
import json,subprocess,sys
P=Path(__file__).resolve().parent
W=P.parent
V=W.parent/'work-native-complete-foundations'
core=json.loads((V/'builds/NativeCompleteFoundations/0001/inputs.json').read_text())
legacy=json.loads((V/'complex-comparison/builds/NativeCompletedComplexGeometry/0001/inputs.json').read_text())
dirs=[str(P),str(V/'complex-comparison'),str(W/'section-faithfulness'),str(W/'phase-recovery')]
for d in (core['LEAN_PATH']+':'+legacy['LEAN_PATH']).split(':'):
 if d not in dirs:dirs.append(d)
c=['python3',str(W/'run_lean.py'),str(Path(sys.argv[1]).resolve())]
for d in dirs:c.extend(['--extra-path',d])
raise SystemExit(subprocess.run(c).returncode)
