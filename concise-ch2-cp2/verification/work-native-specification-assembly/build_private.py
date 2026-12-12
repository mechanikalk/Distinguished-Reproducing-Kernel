"""Strictly build a private whole-Specification assembly module against the fixed canonical155 sources."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

Y = Path(__file__).resolve().parent
R = Y.parents[1]
N = R / 'verification/work-native-kernel-return'
C = N / 'canonical-candidate'
module, attempt = sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', module)
assert re.fullmatch(r'[a-zA-Z0-9-]+', attempt)
source = Y / (module + '.lean')
D = Y / attempt
D.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
cohort = json.loads((N / 'canonical-source-cohort.json').read_text())
assert all(sha(C / p) == h for p, h in cohort['sources'].items())
files = [Path(__file__), source, Y / 'LEAN_PATH', N / 'canonical-source-cohort.json']
for p in cohort['sources']:
    files.extend([C / p, (C / p).with_suffix('.olean')])
files.extend(p for p in Y.glob('*') if p.is_file() and p.suffix in ['.lean', '.olean']
             and p != source.with_suffix('.olean'))
Z = R / 'verification/work-native-finite-expansions'
zcohort = json.loads((Z / 'prototype-source-cohort.json').read_text())
files.append(Z / 'prototype-source-cohort.json')
for item in zcohort['modules']:
    for key in ['source', 'artifact']:
        p = R / item[key]
        assert sha(p) == item[key + '_sha256']
        files.append(p)
pins = {str(p.relative_to(R)): sha(p) for p in files}
dump(D / 'inputs.json', pins)
(D / 'source.lean').write_bytes(source.read_bytes())
command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
           '-DwarningAsError=true', '-o', str(source.with_suffix('.olean')), str(source)]
started = time.monotonic()
with (D / 'compile.log').open('w') as log:
    proc = subprocess.run(command, cwd=Y, env=dict(os.environ,
        LEAN_PATH=(Y / 'LEAN_PATH').read_text().strip()), stdout=log, stderr=subprocess.STDOUT)
unchanged = all(sha(R / p) == h for p, h in pins.items())
result = {'exit_code': proc.returncode, 'seconds': time.monotonic() - started,
          'command': command, 'bound_sources_artifacts_unchanged': unchanged,
          'source_sha256': sha(source), 'inputs_sha256': sha(D / 'inputs.json')}
if proc.returncode == 0:
    result['artifact_sha256'] = sha(source.with_suffix('.olean'))
dump(D / 'result.json', result)
print(json.dumps(result), flush=True)
print((D / 'compile.log').read_text()[-6500:], flush=True)
raise SystemExit(0 if proc.returncode == 0 and unchanged else 1)
