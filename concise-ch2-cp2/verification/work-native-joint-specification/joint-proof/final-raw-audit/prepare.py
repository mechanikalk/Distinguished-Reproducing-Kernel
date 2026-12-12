"""Bind a completed full-joint raw build in an isolated import forest."""
from pathlib import Path
import hashlib, json, re, shutil, sys

A = Path(__file__).resolve().parent
D = A.parent
J = D.parent
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
code_build = D / sys.argv[1]
assert not (A / 'preparation.json').exists()
cr = read(code_build / 'result.json')
assert cr['exit_code'] == 0 and cr['bound_inputs_unchanged']
assert sha(D / 'NativeJointSpecificationCode.lean') == cr['source_sha256']
assert sha(D / 'NativeJointSpecificationCode.olean') == cr['artifact_sha256']
folders = [Path(p) for p in (code_build / 'LEAN_PATH').read_text().strip().split(':')]
assert all('/physics/fpl/v2' not in str(p) for p in folders)
F = A / 'imports'
F.mkdir()
pending = ['NativeJointSpecificationCode']
seen = set()
origins = {}
while pending:
    name = pending.pop()
    if name in seen:
        continue
    seen.add(name)
    rel = Path(name.replace('.', '/'))
    artifact = next((p / rel.with_suffix('.olean') for p in folders
                     if (p / rel.with_suffix('.olean')).exists()), None)
    if artifact is None:
        assert (L / 'lib/lean' / rel.with_suffix('.olean')).exists(), name
        continue
    source = artifact.with_suffix('.lean')
    assert source.exists(), source
    for p in [source, artifact]:
        target = F / rel.with_suffix(p.suffix)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(p, target)
        origins[name + p.suffix] = {'path': str(p), 'sha256': sha(p), 'copy': str(target)}
    pending.extend(re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.read_text(), re.M))

modules = ['NativeJointSpecificationLiteral', 'NativeJointSpecificationStructuralAccepted',
           'NativeJointSpecificationCertificate', 'NativeJointSpecificationCode']
assert set(modules) <= seen
cohort = {m: {ext: origins[m + ext]['sha256'] for ext in ['.lean', '.olean']} for m in modules}
cohort_path = A / 'source-cohort.json'
cohort_path.write_text(json.dumps(cohort, indent=2) + '\n')
B = A / 'source-builds'
B.mkdir()
shutil.copytree(code_build, B / code_build.name)
preparation = {'modules': modules, 'source_origins': origins,
    'source_cohort_path': str(cohort_path), 'code_build': str(code_build),
    'code_build_result_sha256': sha(code_build / 'result.json'),
    'local_modules': len(origins) // 2,
    'scope': 'Actual completed full-joint raw certificate; semantic interpretation audited separately.'}
(A / 'preparation.json').write_text(json.dumps(preparation, indent=2) + '\n')
print(json.dumps({'local_modules': len(origins) // 2, 'modules': modules}))
