from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

D = Path(__file__).resolve().parent
J = D.parent
R = J.parents[1]
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
module, attempt = sys.argv[1:]
assert re.fullmatch(r'NativeJoint[A-Za-z]+', module)
assert re.fullmatch(r'[A-Za-z0-9-]+', attempt)
B = D / attempt
B.mkdir()
source = D / (module + '.lean')
artifact = source.with_suffix('.olean')
folders = [D] + [J / n for n in ['halving-certificate', 'operator-certificate', 'quarter-turn-certificate', 'certificates', 'finite', 'rules', 'normalization', 'algebra',
    'extensions', 'logic', 'elaboration']] + [J, R / 'verification/native-finite-expansion-canonical-checkpoint/candidate']
files = {str(Path(__file__)): sha(Path(__file__)), str(source): sha(source), str(L / 'bin/lean'): sha(L / 'bin/lean')}
pending, seen, dependency_sources = [source], set(), {}
while pending:
    p = pending.pop()
    if p in seen:
        continue
    seen.add(p)
    imports = []
    for line in p.read_text().splitlines():
        m = re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$', line)
        if m:
            imports += m.group(1).split('--', 1)[0].split()
    dependency_sources[str(p)] = imports
    for name in imports:
        rel = Path(name.replace('.', '/') + '.olean')
        q = next((home / rel for home in folders + [L / 'lib/lean'] if (home / rel).exists()), None)
        assert q is not None, name
        assert not name.startswith(('Mathlib', 'Drk')), name
        for f in [q, q.with_suffix('.lean'), Path(str(q) + '.private'), Path(str(q) + '.server')]:
            if f.exists():
                files[str(f)] = sha(f)
        if q.with_suffix('.lean').exists():
            pending.append(q.with_suffix('.lean'))
lp = ':'.join(map(str, folders))
cmd = [str(L / 'bin/lean'), '-DwarningAsError=true', '-R', str(D), '-o', str(artifact), str(source)]
(B / 'source.lean').write_bytes(source.read_bytes())
(B / 'helper.py').write_bytes(Path(__file__).read_bytes())
(B / 'LEAN_PATH').write_text(lp + '\n')
(B / 'inputs.json').write_text(json.dumps({'files': files, 'command': cmd,
    'local_source_imports': dependency_sources, 'scope': 'Closed conditional halving and geometric-guard certificates; no unconditional geometric premises or calculus change.'}, indent=2) + '\n')
start = time.monotonic()
with (B / 'compile.log').open('x') as f:
    proc = subprocess.run(cmd, cwd=D, env={**os.environ, 'LEAN_PATH': lp}, stdout=f, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in files.items())
result = {'exit_code': proc.returncode, 'seconds': time.monotonic() - start, 'command': cmd,
    'inputs_sha256': sha(B / 'inputs.json'), 'bound_inputs_unchanged': unchanged, 'source_sha256': sha(source)}
if proc.returncode == 0:
    result['artifact_sha256'] = sha(artifact)
(B / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
print((B / 'compile.log').read_text()[-14000:], flush=True)
sys.exit(0 if proc.returncode == 0 and unchanged else 1)
