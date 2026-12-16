"""Build only local modules in a fresh directory. The prior reviewed modules stay read-only."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SYS = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
LEAN = SYS / 'bin/lean'
HEIGHT = ROOT.parent / 'work-native-incidence-height'
MODEL = ROOT.parent / 'work-field-model-replay'
PINS = {
    HEIGHT / 'checkpoint.json': '74920f1ee4c1f16daa92278d760d1a9fa319d66ba42fe0e9e77fd391d4fe9b2f',
    HEIGHT / 'reviews/checkpoint-review.json': '92b6aa70baf7ee68375663af42945621bab3b0fa5e666b38e038f88e300a92fe',
    MODEL / 'verified.json': 'f520c81b46aeb09ad7e37bdfa8ff190296251136f5433d1b1591045eec4aab11'
}
EXTERNAL = {
    'Lean': SYS / 'lib/lean/Lean.olean',
    'Init': SYS / 'lib/lean/Init.olean',
    'NativeIncidenceHeightEntry': HEIGHT / 'NativeIncidenceHeightEntry.olean',
    'NativeIntrinsicBitsEntry': ROOT.parent / 'work-native-intrinsic-bits/NativeIntrinsicBitsEntry.olean',
}

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def sha(path):
    with Path(path).open('rb') as f:
        h = hashlib.sha256()
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True) + '\n')

def load(path):
    return json.loads(Path(path).read_text())

def manifest():
    for path, digest in PINS.items():
        require(sha(path) == digest, path)
    cp = load(HEIGHT / 'checkpoint.json')
    require(sha(LEAN) == cp['compiler_sha256'], 'compiler')
    for m, digest in load(MODEL / 'verified.json')['audit']['modules'].items():
        require(sha(ROOT / (m+'.lean')) == digest, m)
    require(sha(ROOT / 'CanonicalCode.lean') == sha(MODEL / 'CanonicalCode.lean'), 'canonical codes')
    modules = (ROOT / 'modules.txt').read_text().splitlines()
    require(modules == sorted(p.stem for p in ROOT.glob('*.lean') if p.stem != 'FieldReplay'), 'module list')
    modules.append('FieldReplay')
    graph = {}
    for m in modules:
        imports = re.findall(r'^import (\w+)$', (ROOT / (m+'.lean')).read_text(), re.M)
        require(set(imports) <= set(modules) | set(EXTERNAL), m)
        graph[m] = [d for d in imports if d in modules]
    order = list(TopologicalSorter(graph).static_order())
    require(order[-2:] == ['FieldSelection', 'FieldReplay'], 'entry points')
    return order, graph

def build():
    order, graph = manifest()
    archive = ROOT / 'builds'
    archive.mkdir(exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix='clean-', dir=archive))
    print(fresh, flush=True)
    sources = [m+'.lean' for m in order] + ['modules.txt', 'lean_path.txt', 'build.py']
    for f in sources:
        shutil.copyfile(ROOT / f, fresh / f)
    old = (fresh / 'lean_path.txt').read_text().strip().split(':')
    require(all(Path(p).is_absolute() and ROOT not in [Path(p), *Path(p).parents] for p in old), 'search path')
    paths = ':'.join([str(fresh)] + old)
    env = dict(os.environ, LEAN_PATH=paths, LEAN_SYSROOT=str(SYS))
    env.pop('LEAN_SRC_PATH', None)
    commands = []
    for m in order:
        print(m, flush=True)
        cmd = [str(LEAN), '-DwarningAsError=true', '-R', str(fresh)]
        dep = cmd + ['--deps', m+'.lean']
        resolved = subprocess.check_output(dep, cwd=fresh, env=env, text=True).splitlines()
        expect = {fresh/(d+'.olean') for d in graph[m]} | {EXTERNAL['Init']}
        for d in EXTERNAL:
            if re.search(r'^import '+d+'$', (fresh/(m+'.lean')).read_text(), re.M):
                expect.add(EXTERNAL[d])
        require(set(map(Path, resolved)) == expect, (m, resolved, expect))
        cmd += [m+'.lean', '-o', m+'.olean']
        with (fresh / (m+'.log')).open('wb') as log:
            r = subprocess.run(cmd, cwd=fresh, stdout=log, stderr=subprocess.STDOUT, env=env)
        output = (fresh/(m+'.log')).read_text()
        require(r.returncode == 0 and not any(x in output for x in ('depends on axioms', 'PANIC', 'error:', 'warning:')), (m, output[:2000]))
        commands.append(dict(command=cmd, resolved=resolved, code=r.returncode))
    probe = ROOT / 'checks/Selection.lean'
    shutil.copyfile(probe, fresh / 'Selection.lean')
    r = subprocess.run([str(LEAN), '-DwarningAsError=true', '-R', str(fresh), 'Selection.lean'],
                       cwd=fresh, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (fresh / 'Selection.log').write_text(r.stdout)
    require(r.returncode == 0 and sha(probe) == sha(fresh/'Selection.lean'), 'selection comparison')
    require(all(sha(ROOT/f)==sha(fresh/f) for f in sources), 'source changed during build')
    save(fresh/'result.json', dict(LEAN_PATH=paths, LEAN_SYSROOT=str(SYS), compiler=sha(LEAN), commands=commands,
        files={f.name:sha(f) for f in fresh.iterdir() if f.is_file()}))
    print((fresh/'FieldReplay.log').read_text(), flush=True)
    return fresh

if __name__ == '__main__':
    build()

