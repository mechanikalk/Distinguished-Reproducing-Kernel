"""Strict isolated pure-logical joint proof builds with exact import pins."""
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
directories = [DROOT, J / 'certificates', J / 'extensions', J / 'logic', J / 'elaboration', J]
names = {
    J: ['NativeJointSyntax', 'NativeJointSentence'],
    J / 'certificates': ['NativeJointCertificateBuilders'],
    J / 'extensions': ['NativeJointExtensible', 'NativeJointExtensibleChecker'],
    J / 'logic': ['NativeJointSubstitution', 'NativeJointDerivation', 'NativeJointDecidable'],
    J / 'elaboration': ['NativeJointElaboration', 'NativeJointTypedMeaning',
                       'NativeJointSentenceStaged', 'NativeJointGenericSentence']}
paths = [Path(__file__), source]
for directory, modules in names.items():
    for name in modules:
        for suffix in ['.lean', '.olean']:
            paths.append(directory / (name + suffix))
paths.extend(p for p in DROOT.glob('*') if p.is_file()
             and p.suffix in ['.lean', '.olean'] and p != source.with_suffix('.olean'))
pins = {str(p): sha(p) for p in sorted(set(paths))}
(D / 'inputs.json').write_text(json.dumps(pins, indent=2) + '\n')
(D / 'source.lean').write_bytes(source.read_bytes())
(D / 'helper.py').write_bytes(Path(__file__).read_bytes())
command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
           '-DwarningAsError=true', '-R', str(DROOT), '-o', str(source.with_suffix('.olean')), str(source)]
started = time.monotonic()
with (D / 'compile.log').open('w') as log:
    p = subprocess.run(command, cwd=DROOT, env=dict(os.environ, LEAN_PATH=':'.join(map(str, directories))),
                       stdout=log, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in pins.items())
result = {'exit_code': p.returncode, 'seconds': time.monotonic() - started, 'command': command,
          'bound_inputs_unchanged': unchanged, 'source_sha256': sha(source),
          'inputs_sha256': sha(D / 'inputs.json')}
if p.returncode == 0:
    result['artifact_sha256'] = sha(source.with_suffix('.olean'))
(D / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
print((D / 'compile.log').read_text()[-10000:], flush=True)
sys.exit(0 if p.returncode == 0 and unchanged else 1)
