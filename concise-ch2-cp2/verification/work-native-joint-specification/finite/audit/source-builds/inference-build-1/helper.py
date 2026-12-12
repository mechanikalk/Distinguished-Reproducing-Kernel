"""Strict private finite-sum builds; preserve every attempt and input hash."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time
DROOT = Path(__file__).resolve().parent
J = DROOT.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
module, attempt = sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', module)
assert re.fullmatch(r'[A-Za-z0-9-]+', attempt)
D = DROOT / attempt
D.mkdir()
source = DROOT / (module + '.lean')
directories = [DROOT, J / 'extensions', J / 'logic', J / 'elaboration', J]
paths = [Path(__file__), source]
for directory in directories:
    paths.extend(p for p in directory.glob('*') if p.is_file()
                 and p.suffix in ['.lean', '.olean'] and p != source.with_suffix('.olean'))
for p in [J / 'elaboration/generic-source-cohort.json', J / 'logic/source-cohort.json',
          J / 'extensions/source-cohort.json']:
    paths.append(p)
pins = {str(p): sha(p) for p in sorted(set(paths))}
(D / 'inputs.json').write_text(json.dumps(pins, indent=2) + '\n')
(D / 'source.lean').write_bytes(source.read_bytes())
(D / 'helper.py').write_bytes(Path(__file__).read_bytes())
command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
           '-DwarningAsError=true', '-R', str(DROOT), '-o',
           str(source.with_suffix('.olean')), str(source)]
started = time.monotonic()
with (D / 'compile.log').open('w') as log:
    process = subprocess.run(command, cwd=DROOT,
        env=dict(os.environ, LEAN_PATH=':'.join(map(str, directories))),
        stdout=log, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in pins.items())
result = {'exit_code': process.returncode, 'seconds': time.monotonic() - started,
          'command': command, 'bound_inputs_unchanged': unchanged,
          'source_sha256': sha(source), 'inputs_sha256': sha(D / 'inputs.json')}
if process.returncode == 0:
    result['artifact_sha256'] = sha(source.with_suffix('.olean'))
(D / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
print((D / 'compile.log').read_text()[-10000:], flush=True)
sys.exit(0 if process.returncode == 0 and unchanged else 1)
