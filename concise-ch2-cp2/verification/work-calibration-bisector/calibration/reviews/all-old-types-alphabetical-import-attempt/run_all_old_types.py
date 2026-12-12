from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

D = Path(__file__).resolve().parent
R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
B = R/'verification/calibration-bisector-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
pins = read(D/'all-old-type-inputs.json')
assert pins['ready'] is True and pins['pending'] == []
assert sha(D/'AllOldTypes.lean') == pins['comparison_source_sha256']
old = read(R/pins['old_artifact_input_manifest'])
assert len(old) == 105
old_physical = {}
for original,h in old.items():
    p = D.parent/'Concise'/Path(original).relative_to(R/'.lake/build/lib/lean/Concise')
    assert sha(p) == h
    old_physical[str(p)] = h
main_cache = R/'.lake/build/lib/lean'
main_artifacts = {str(p):sha(p) for p in [main_cache/'Concise.olean',*sorted((main_cache/'Concise').rglob('*.olean'))]}
assert len(main_artifacts) == 111
sources = {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(sources) == 111
assert sources == read(R/'verification/work-calibration-bisector/application-result.json')['source_sha256']
inputs = {'baseline_manifest_sha256':sha(B/'manifest.json'),'old_physical_artifacts':old_physical,
          'main_artifacts':main_artifacts,'source_sha256':sources,
          'comparison_source_sha256':sha(D/'AllOldTypes.lean')}
assert not (D/'all-old-type-comparison.json').exists()
(D/'all-old-type-artifact-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
env = dict(os.environ)
env['LEAN_PATH'] = (D.parent/'LEAN_PATH').read_text().strip()
env['LEAN_NUM_THREADS'] = '1'
cmd = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
       '-DwarningAsError=true','-R',str(D),str(D/'AllOldTypes.lean')]
start = time.time()
with (D/'AllOldTypes.log').open('w') as log:
    process = subprocess.run(cmd,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT)
result = {'returncode':process.returncode,'elapsed_seconds':time.time()-start,'command':cmd,
          'source_sha256':sha(D/'AllOldTypes.lean'),'inputs_sha256':sha(D/'all-old-type-artifact-inputs.json')}
for path,h in {**old_physical,**main_artifacts}.items():
    assert sha(Path(path)) == h, path
assert all(sha(R/p)==h for p,h in sources.items())
result['source_and_artifact_hashes_unchanged'] = True
(D/'AllOldTypes-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
print((D/'AllOldTypes.log').read_text())
raise SystemExit(process.returncode)
