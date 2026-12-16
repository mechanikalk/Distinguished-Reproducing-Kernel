from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

D = Path(__file__).resolve().parent
R = D.parents[2]
J = R / 'verification/work-native-joint-specification'
C = J / 'conditional-halving'
F = C / 'checkpoint'
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
module, attempt, mode = sys.argv[1:]
assert re.fullmatch(r'NativeJoint[A-Za-z]+', module)
assert re.fullmatch(r'[a-z0-9-]+', attempt) and mode in ['raw', 'full']
B = D / attempt
B.mkdir()
source = D / (module + '.lean')
artifact = D / (module + '.olean')
old_lp = (C / 'code-build-1/LEAN_PATH').read_text().strip().split(':')
roots = list(dict.fromkeys([D, F, F / 'imported-boundaries'] + [Path(x) for x in old_lp]))
if L / 'lib/lean' not in roots: roots.append(L / 'lib/lean')
authority = {}
authority_inputs = []
for n in ['raw-build-1', 'code-build-1', 'meaning-build-1', 'membership-build-1']:
    p = C / n / 'inputs.json'
    authority_inputs.append(p)
    for f, h in read(p)['files'].items():
        if f in authority: assert authority[f] == h, f
        authority[f] = h
manifest = read(F / 'manifest.json')
for rel, h in manifest['files'].items(): authority[str(F / rel)] = h
files = {str(p): sha(p) for p in [Path(__file__), source, L / 'bin/lean', F / 'manifest.json'] + authority_inputs}
sidecars = []
pending, seen, source_imports, resolved = [source], set(), {}, {}
while pending:
    src = pending.pop()
    if src in seen: continue
    seen.add(src)
    names = []
    for line in src.read_text().splitlines():
        m = re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$', line)
        if m: names += m.group(1).split('--', 1)[0].split()
    source_imports[str(src)] = names
    for name in names:
        if mode == 'raw': assert not name.startswith(('Mathlib', 'Drk')), name
        rel = Path(*name.split('.')).with_suffix('.olean')
        target = next((root / rel for root in roots if (root / rel).is_file()), None)
        assert target is not None, name
        h = sha(target)
        if not target.is_relative_to(D) and not target.is_relative_to(L):
            assert authority.get(str(target)) == h, ('unbound prior artifact', target)
        files[str(target)] = h
        resolved[name] = {'artifact': str(target), 'sha256': h}
        for suffix in ['.olean.private', '.olean.server', '.ilean', '.ir']:
            p = target.with_suffix(suffix)
            row = {'module': name, 'path': str(p), 'exists': p.exists()}
            if p.exists(): row['sha256'] = sha(p); files[str(p)] = row['sha256']
            sidecars.append(row)
        prior_source = target.with_suffix('.lean')
        if prior_source.is_file():
            h = sha(prior_source)
            if not prior_source.is_relative_to(D) and not prior_source.is_relative_to(L):
                assert authority.get(str(prior_source)) == h, ('unbound prior source', prior_source)
            files[str(prior_source)] = h
            pending.append(prior_source)
lp = ':'.join(map(str, roots))
cmd = [str(L / 'bin/lean'), '-DwarningAsError=true', '-R', str(D), '-o', str(artifact), str(source)]
(B / 'source.lean').write_bytes(source.read_bytes())
(B / 'helper.py').write_bytes(Path(__file__).read_bytes())
(B / 'LEAN_PATH').write_text(lp + '\n')
(B / 'inputs.json').write_text(json.dumps({'files': files, 'sidecar_locations': sidecars,
    'source_imports': source_imports, 'resolved_primary_artifacts': resolved, 'command': cmd,
    'mode': mode, 'cwd': str(D), 'LEAN_PATH': lp,
    'scope': 'Strict bounded module build with unchanged frozen conditional-halving imports. Co-located source import closure and selected external artifacts are bound; this is not a full imported-environment audit.'}, indent=2, sort_keys=True) + '\n')
start = time.monotonic()
with (B / 'compile.log').open('x') as log:
    proc = subprocess.run(cmd, cwd=D, env={**os.environ, 'LEAN_PATH': lp}, stdout=log, stderr=subprocess.STDOUT)
unchanged = all(Path(p).is_file() and sha(p) == h for p,h in files.items())
unchanged = unchanged and all(Path(r['path']).exists() == r['exists'] for r in sidecars)
result = {'status': 'passed' if proc.returncode == 0 and unchanged else 'failed',
    'exit_code': proc.returncode, 'seconds': time.monotonic() - start, 'command': cmd,
    'inputs_sha256': sha(B / 'inputs.json'), 'bound_inputs_unchanged': unchanged,
    'source_sha256': sha(source), 'source_snapshot_sha256': sha(B / 'source.lean'),
    'compile_log_sha256': sha(B / 'compile.log'), 'mode': mode,
    'native_c_requested': False, 'editor_info_requested': False}
if proc.returncode == 0: result['artifact_sha256'] = sha(artifact)
(B / 'result.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps(result), flush=True)
print((B / 'compile.log').read_text()[-16000:], flush=True)
sys.exit(0 if result['status'] == 'passed' else 1)
