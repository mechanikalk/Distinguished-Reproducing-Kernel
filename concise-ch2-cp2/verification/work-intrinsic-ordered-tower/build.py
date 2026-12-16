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
MODEL = ROOT.parent / 'work-intrinsic-finite-centres'
FIELD = ROOT.parent / 'work-field-witness'
PINS = {
    FIELD / 'checkpoint.json': '82ca0298c02dcac8b43f7ef3a1c19f3ca5005a3cfc8bd284ea1d472564a2fd1f',
    MODEL / 'checkpoint.json': 'b975873e08050df52891c39138055d2bb710c06da3510a5915a20a058fe003be',
    HEIGHT / 'checkpoint.json': '74920f1ee4c1f16daa92278d760d1a9fa319d66ba42fe0e9e77fd391d4fe9b2f',
}
EXTERNAL = {
    'Lean': SYS / 'lib/lean/Lean.olean',
    'Init': SYS / 'lib/lean/Init.olean',
    'FiniteEntry': MODEL / 'FiniteEntry.olean',
    **{m: FIELD / (m+'.olean') for m in ('ConstructedField','TowerField','QuadraticStep','SquareBase')},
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
    require((ROOT / 'lean_path.txt').read_text().strip() ==
            str(MODEL) + ':' + (MODEL / 'lean_path.txt').read_text().strip(), 'prior search path')
    blocked = (ROOT / 'forbidden.txt').read_text().splitlines()
    expected = sorted(p.stem for p in (ROOT.parent / 'work-native-family-selection').glob('Native*.lean'))
    require(blocked == expected and {'NativeIncidenceSolution','NativeFourFamilySearch'} <= set(blocked),
            'incomplete exclusions')
    modules = (ROOT / 'modules.txt').read_text().splitlines()
    require(modules == sorted(p.stem for p in ROOT.glob('*.lean') if p.stem != 'OrderReplay'), 'module list')
    modules.append('OrderReplay')
    graph = {}
    for m in modules:
        imports = re.findall(r'^import (\w+)$', (ROOT / (m+'.lean')).read_text(), re.M)
        require(set(imports) <= set(modules) | set(EXTERNAL), m)
        graph[m] = [d for d in imports if d in modules]
    order = list(TopologicalSorter(graph).static_order())
    require(order[-2:] == ['OrderEntry', 'OrderReplay'], 'entry points')
    return order, graph

def build():
    order, graph = manifest()
    archive = ROOT / 'builds'
    archive.mkdir(exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix='clean-', dir=archive))
    print(fresh, flush=True)
    sources = [m+'.lean' for m in order] + ['modules.txt', 'forbidden.txt', 'lean_path.txt', 'build.py']
    for f in sources:
        shutil.copyfile(ROOT / f, fresh / f)
    old = (fresh / 'lean_path.txt').read_text().strip().split(':')
    require(all(Path(p).is_absolute() and ROOT not in [Path(p), *Path(p).parents] for p in old), 'search path')
    paths = ':'.join([str(fresh)] + old)
    env = dict(os.environ, LEAN_PATH=paths, LEAN_SYSROOT=str(SYS))
    env.pop('LEAN_SRC_PATH', None)
    def compile_module(m):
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
        return dict(command=cmd, resolved=resolved, code=r.returncode)

    from concurrent.futures import ThreadPoolExecutor
    levels = TopologicalSorter(graph)
    levels.prepare()
    by_module = {}
    with ThreadPoolExecutor(max_workers=3) as executor:
        while levels.is_active():
            ready = levels.get_ready()
            for name, result in zip(ready, executor.map(compile_module, ready)):
                by_module[name] = result
            levels.done(*ready)
    commands = [by_module[m] for m in order]
    shutil.copyfile(ROOT/'probes/Scope.lean', fresh/'Scope.lean')
    cmd = [str(LEAN), '-DwarningAsError=true', '-R', str(fresh), 'Scope.lean']
    probe = subprocess.check_output(cmd, cwd=fresh, env=env, text=True)
    (fresh/'Scope.log').write_text(probe)
    require(probe.count('depends on axioms:') == 4 and
            all(probe.count(axiom) == 4 for axiom in ('propext','Classical.choice','Quot.sound')),
            'boundary changed')
    require(all(sha(ROOT/f)==sha(fresh/f) for f in sources), 'source changed during build')
    save(fresh/'result.json', dict(LEAN_PATH=paths, LEAN_SYSROOT=str(SYS), compiler=sha(LEAN), commands=commands,
        files={f.name:sha(f) for f in fresh.iterdir() if f.is_file()}))
    print((fresh/'OrderReplay.log').read_text(), flush=True)
    return fresh

if __name__ == '__main__':
    build()
