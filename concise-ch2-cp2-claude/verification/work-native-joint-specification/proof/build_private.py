"""Strict private build of the ordinary joint-sentence external assembly."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

DROOT = Path(__file__).resolve().parent
R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
J = DROOT.parent
Y = R / 'verification/work-native-kernel-return'
Z = R / 'verification/work-native-finite-expansions'
W = R / 'verification/work-native-specification-assembly'
C = Y / 'canonical-candidate'
module, attempt = sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', module)
assert re.fullmatch(r'[a-zA-Z0-9-]+', attempt)
source = DROOT / (module + '.lean')
D = DROOT / attempt
D.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
files = [Path(__file__), source]
cohort = json.loads((Y / 'canonical-source-cohort.json').read_text())
files.append(Y / 'canonical-source-cohort.json')
for p, h in cohort['sources'].items():
    assert sha(C / p) == h, p
    files.extend([C / p, (C / p).with_suffix('.olean')])
for directory, names in [
    (J / 'rows', ['NativeSectionRows']),
    (J / 'model', ['NativeJointSourceModel', 'NativeJointRelationModel']),
    (W, ['NativeSpecificationAssembly']),
    (Z, ['NativeAdjointKernelCore', 'NativeAdjointKernelMeaning', 'NativeFiniteSumCore',
         'NativeFiniteSumSemantics', 'NativeFiniteSumCodecs', 'NativeExpansionCore',
         'NativeExpansionMeaning', 'NativeFiniteSumInterpretation',
         'NativeFiniteSumMembership', 'NativeExpansionMembership'])]:
    for name in names:
        files.extend([directory / (name + '.lean'), directory / (name + '.olean')])
pins = {str(p.relative_to(R)): sha(p) for p in files}
dump(D / 'inputs.json', pins)
(D / 'source.lean').write_bytes(source.read_bytes())
lean_path = ':'.join(map(str, [DROOT, W, Z])) + ':' + (J / 'model/LEAN_PATH').read_text().strip()
(D / 'LEAN_PATH').write_text(lean_path + '\n')
command = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
           '-DwarningAsError=true', '-o', str(source.with_suffix('.olean')), str(source)]
started = time.monotonic()
with (D / 'compile.log').open('w') as log:
    proc = subprocess.run(command, cwd=DROOT, env=dict(os.environ, LEAN_PATH=lean_path),
                          stdout=log, stderr=subprocess.STDOUT)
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
