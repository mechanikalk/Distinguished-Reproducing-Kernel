from pathlib import Path
import json,subprocess,sys
V=Path(__file__).resolve().parents[1];R=V.parents[1]
core=json.loads((R/'verification/work-native-section-completion/builds/NativeSectionCompletion/0001/inputs.json').read_text())
legacy=json.loads((R/'verification/work-datum-foundations/full-datum-bridge/builds/NativeGaussianComplexBridge/0003/result.json').read_text())
dirs=[str(V/'complex-comparison'),str(R/'verification/work-datum-foundations/full-datum-bridge')]
for d in (core['LEAN_PATH']+':'+legacy['LEAN_PATH']).split(':'):
 if d not in dirs:dirs.append(d)
c=['python3',str(V/'run_lean.py'),str(Path(sys.argv[1]).resolve())]
for d in dirs:c.extend(['--extra-path',d])
raise SystemExit(subprocess.run(c).returncode)
