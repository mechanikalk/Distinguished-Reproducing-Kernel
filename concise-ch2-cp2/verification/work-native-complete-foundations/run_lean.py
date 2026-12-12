"""Strict, recorded local builds for new isolated completeness and completed-semantics modules."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import time

F = Path(__file__).resolve().parent
R = F.parents[1]
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path)
parser.add_argument('--extra-path', action='append', default=[])
args = parser.parse_args()
src = args.source.resolve()
assert src.is_relative_to(F) and src.suffix == '.lean'
base = src.parent / 'builds' / src.stem
base.mkdir(parents=True, exist_ok=True)
attempt = base / f'{len(list(base.iterdir())) + 1:04d}'
attempt.mkdir()
snapshot = attempt / src.name
shutil.copyfile(src, snapshot)
path = ':'.join([str(src.parent), *args.extra_path, str(R / '.lake/build/lib/lean'), str(L / 'lib/lean')])
env = dict(os.environ)
env.pop('LEAN_SRC_PATH', None)
env.update(LEAN_PATH=path, LEAN_SYSROOT=str(L))
out = attempt / (src.stem + '.olean')
cmd = [str(L / 'bin/lean'), '-DwarningAsError=true', '-R', str(src.parent), '-o', str(out), str(src)]
inputs = {'command': cmd, 'cwd': str(R), 'LEAN_PATH': path, 'source_sha256': sha(src),
          'compiler_sha256': sha(L / 'bin/lean'), 'source_snapshot': str(snapshot)}
(attempt / 'inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
deps = subprocess.run([str(L / 'bin/lean'), '--deps', str(src)], cwd=R, env=env,
                      capture_output=True, text=True)
(attempt / 'deps.stdout').write_text(deps.stdout)
(attempt / 'deps.stderr').write_text(deps.stderr)
assert deps.returncode == 0, deps.stderr
dependency_files = {p: sha(p) for p in deps.stdout.splitlines() if p.strip()}
start = time.monotonic()
with (attempt / 'output.log').open('x') as log:
    process = subprocess.run(cmd, cwd=R, env=env, stdout=log, stderr=subprocess.STDOUT)
unchanged = sha(src) == sha(snapshot) == inputs['source_sha256'] and all(sha(p) == h for p, h in dependency_files.items())
passed = process.returncode == 0 and unchanged and out.is_file()
report = {'status': 'passed' if passed else 'failed', 'exit_code': process.returncode,
          'seconds': time.monotonic() - start, 'source': str(src), 'source_sha256': sha(src),
          'dependencies': dependency_files, 'inputs_sha256': sha(attempt / 'inputs.json'),
          'output_log_sha256': sha(attempt / 'output.log'), 'inputs_unchanged': unchanged,
          'command': cmd, 'LEAN_PATH': path}
if passed:
    report['artifact_sha256'] = sha(out)
    report['artifact'] = str(out)
    shutil.copyfile(out, src.with_suffix('.olean'))
(attempt / 'result.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'result': str(attempt / 'result.json'), 'status': report['status'], 'seconds': report['seconds']}))
print((attempt / 'output.log').read_text())
raise SystemExit(0 if passed else 1)
