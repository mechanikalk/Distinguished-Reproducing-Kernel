from pathlib import Path
import json,subprocess,sys
T=Path(__file__).resolve().parents[1];R=T.parents[1]
p=json.loads((R/'verification/work-datum-foundations/full-datum-bridge/builds/NativeGaussianComplexBridge/0003/result.json').read_text())
c=['python3',str(T/'run_lean.py'),str(Path(sys.argv[1]).resolve()),'--extra-path',str(T/'positive-rules'),'--extra-path',str(T/'inverse-certificates')]
positive=json.loads((T/'positive-rules/builds/conclusions-1/inputs.json').read_text())
for d in positive['LEAN_PATH'].split(':'):
 if d not in c:c.extend(['--extra-path',d])
for d in p['LEAN_PATH'].split(':'):
 if '/.lake/packages/' in d:c.extend(['--extra-path',d])
raise SystemExit(subprocess.run(c).returncode)
