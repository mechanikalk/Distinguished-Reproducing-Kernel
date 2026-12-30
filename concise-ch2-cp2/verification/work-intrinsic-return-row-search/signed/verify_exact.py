"""Check only the standalone scale argument. No Lake, build, or olean writes."""
import hashlib
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import lean_guard as guard

LEAN = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
OLD = ROOT.parent / 'work-intrinsic-return-row-orbit/proof-index.tsv'
LEDGER_HASH = '5f0f9261697833829b6a658ade04141f20c8af24a72265b5bb24e946e20aaea3'
SOURCES = ['SignedExactKernel', 'SignedExactFlat', 'SignedExactReturn', 'SignedExactMotion', 'SignedExactGraph', 'SignedExactOverlap', 'SignedExactIntrinsic', 'SignedExactPlacement', 'SignedExactWhole', 'SignedExactCoherent', 'SignedExactFour', 'SignedExactRecover']
EXTENSIONS = ['SignedExactInverse', 'SignedExactMate', 'SignedExactOrthogonal', 'SignedExactRoots', 'SignedExactExample']
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint'
REPORT = HERE / 'exact-check.txt'

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def make_source():
    """Keep the original definitions under their original qualified names."""
    pins = [line.split('\t') for line in (HERE/'exact-inputs.tsv').read_text().splitlines()[1:]]
    dual = [line.split('\t') for line in (HERE/'exact-dual-inputs.tsv').read_text().splitlines()[1:]]
    keys = {(m, n) for m, n, _ in pins + dual}
    names = {}
    hash_obj = hashlib.sha256()
    with OLD.open('rb') as ledger:
        for raw in ledger:
            hash_obj.update(raw)
            full, module, kind, _ = raw.split(b'\t', 3)
            key = module.decode(), full.rsplit(b'.', 1)[-1].decode()
            if key in keys and kind == (b'inductive' if key[1] == 'ProbeSum' else b'definition'):
                require(key not in names, key)
                names[key] = full.decode()
    require(hash_obj.hexdigest() == LEDGER_HASH and names.keys() == keys, 'ledger drift')
    roots = [Path(p) for p in (ROOT/'lean_path.txt').read_text().strip().split(':')]
    chunks = ['import Init', 'set_option autoImplicit false', 'set_option genInjectivity false']
    expected = []
    for mod, name, sha in pins:
        target = next(p for r in roots if (p := r / (mod + '.lean')).is_file())
        data = target.read_text()
        blocks = re.findall(r'^def ' + re.escape(name) + r' .*?(?=\n\n)', data, re.M|re.S)
        require(len(blocks) == 1 and digest(blocks[0].encode()) == sha, name)
        full = names[mod, name]
        space = full.rsplit('.', 1)[0]
        chunks += ['namespace ' + space]
        if name == 'Aligned':
            chunks += ['open Concise.NativeIncidencePlane (Radial)']
        chunks += ['variable {X : Type}', blocks[0], '#print axioms ' + name, 'end ' + space]
        expected.append(full)
    # Only the existing placement predicate is needed from the signed geometry.
    rectangle = (HERE/'SignedAltRectangle.lean').read_text()
    block, = re.findall(r'^def hs_rectangle .*?(?=\n\n)', rectangle, re.M|re.S)
    require(digest(block.encode()) == '3076ccfa40988247d6a817a7381aa87e02c07529e7454a37e631e491d26662d2',
            'placement predicate changed')
    require(('namespace ' + NS + '\n') in rectangle, 'placement namespace changed')
    chunks += ['namespace ' + NS, 'open Concise.NativeIncidencePlane (Origin)',
               'open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane',
               'variable {X : Type}', block, '#print axioms hs_rectangle', 'end ' + NS]
    expected.append(NS + '.hs_rectangle')
    def add_module(module):
        data = (HERE / (module+'.lean')).read_text()
        data = re.sub(r'\A(?:import [\w.]+\n)+', '', data)
        require(data.count('namespace '+NS+'\n') == 1, module)
        local = re.findall(r'^(?:def|theorem) (hs_\w+)', data, re.M)
        require(local == re.findall(r'^#print axioms (\w+)', data, re.M), module)
        expected.extend(NS + '.' + n for n in local)
        chunks.append(data)
    for module in SOURCES:
        add_module(module)
    # Follow the old proof file with the definitions needed for the return
    # through the other face. No precompiled project code enters the check.
    for mod, name, sha in dual:
        target = next(p for r in roots if (p := r / (mod + '.lean')).is_file())
        kind = 'structure' if name == 'ProbeSum' else 'def'
        block, = re.findall('^' + kind + ' ' + re.escape(name) + r' .*?(?=\n\n)',
                            target.read_text(), re.M|re.S)
        require(digest(block.encode()) == sha, name)
        full = names[mod, name]
        space = full.rsplit('.', 1)[0]
        chunks.append('namespace ' + space)
        if name == 'ProbeSum':
            chunks.append('open Concise.NativeIncidencePlane (Origin Same)')
        if name == 'sx_quiet':
            chunks.append('open Concise.NativeIncidencePlane (Radial)')
        chunks += ['variable {X : Type}', block, '#print axioms ' + name, 'end ' + space]
        expected.append(full)
    mate = (HERE/'SignedMate.lean').read_text()
    block, = re.findall(r'^def hs_mate .*?(?=\n\n)', mate, re.M|re.S)
    require(digest(block.encode()) == '8cc511ae4cde3c5367300a62d2840848ec10dcf979cb8a08a4ba9b7fc73dc1ff'
            and ('namespace ' + NS + '\n') in mate, 'mate predicate changed')
    chunks += ['namespace ' + NS, 'open Concise.NativeIncidenceDiagram.LocalBook.Profile',
               'open ' + NS.rsplit('.',1)[0], 'variable {X : Type}', block,
               '#print axioms hs_mate', 'end ' + NS]
    expected.append(NS + '.hs_mate')
    for module in EXTENSIONS:
        add_module(module)
    joined = '\n\n'.join(chunks) + '\n'
    require(len(joined.encode()) < 128000, 'standalone limit')
    require(re.findall(r'^import (.*)$', joined, re.M) == ['Init'], 'extra import')
    require(not re.search(r'\b(?:sorry|admit|axiom|noncomputable|unsafe|native_decide|run_cmd|extern|partial|implemented_by)\b|#(?:eval|reduce)', joined), 'unexpected directive')
    require(len(expected) == len(set(expected)), 'duplicate')
    return joined, expected

def budget():
    # Use the same shared lock and process RSS monitor as the other local checks.
    guard.LEAN_MB = 512
    guard.RSS_MB = 1024
    signal.signal(signal.SIGTERM, guard.interrupt)
    signal.signal(signal.SIGHUP, guard.interrupt)
    os.environ['LEAN_SYSROOT'] = str(LEAN)
    os.environ.pop('LEAN_PATH', None)
    os.environ.pop('LEAN_SRC_PATH', None)

def verify(source):
    budget()
    with tempfile.TemporaryDirectory(prefix='concise-exact-') as tmp:
        path = Path(tmp) / 'Exact.lean'
        path.write_text(source)
        args = ['-DwarningAsError=true','-R',tmp,str(path)]
        with tempfile.TemporaryFile('w+b') as log:
            sys.stdout.flush()
            saved = os.dup(1)
            try:
                os.dup2(log.fileno(),1)
                rc = guard.main(str(LEAN/'bin/lean'),args)
            finally:
                os.dup2(saved,1)
                os.close(saved)
            log.seek(0)
            out = log.read().decode()
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    mb = peak / (1024**2 if sys.platform == 'darwin' else 1024)
    print(f'Child peak RSS {mb:.1f} MiB')
    if rc:
        print('\n'.join(line.split('Exact.lean:')[-1] for line in out.splitlines() if 'error' in line or 'warning' in line)[:1000])
        print('\n'.join(line for line in out.splitlines() if 'does not depend on any axioms' not in line)[:1720])
        raise SystemExit(rc)
    return out, mb

def publish(source, expected, write):
    """Keep a portable copy of exactly the text covered by the validated receipt."""
    directory = HERE / 'standalone'
    inputs = [s.split('\t')[0] for s in (HERE/'exact-inputs.tsv').read_text().splitlines()[1:]]
    inputs.append('SignedAltRectangle')
    for m in SOURCES:
        entries = re.findall(r'^#print axioms (\w+)', (HERE/(m+'.lean')).read_text(), re.M)
        inputs.extend([m] * len(entries))
    inputs.extend(s.split('\t')[0] for s in (HERE/'exact-dual-inputs.tsv').read_text().splitlines()[1:])
    inputs.append('SignedMate')
    for m in EXTENSIONS:
        entries = re.findall(r'^#print axioms (\w+)', (HERE/(m+'.lean')).read_text(), re.M)
        inputs.extend([m] * len(entries))
    declarations = [(line, *match.groups()) for line, text in enumerate(source.splitlines(), 1)
                    if (match := re.match(r'^(def|theorem|structure) (\w+)', text))]
    require(len(expected) == len(inputs) == len(declarations), 'inventory size')
    rows = ['declaration\tkind\tsource_module\tstandalone_line\taxioms']
    for full, module, (line, kind, name) in zip(expected, inputs, declarations):
        require(full.endswith('.' + name), 'declaration order')
        rows.append(f'{full}\t{kind}\t{module}\t{line}\t[]')
    if write:
        directory.mkdir(exist_ok=True)
    for name, content in [('Exact.lean', source), ('inventory.tsv', '\n'.join(rows)+'\n')]:
        path = directory / name
        if write:
            path.write_bytes(content.encode())
        require(path.read_bytes() == content.encode(), f'outdated standalone file {name}')

def main():
    require(sys.argv[1:] in [[], ['--run'], ['--source'], ['--export']], 'use --source, --run, --export or no arguments')
    source, expected = make_source()
    header = 'standalone source sha256 ' + digest(source.encode())
    print(header, len(expected), 'declarations')
    if '--source' in sys.argv:
        return
    if '--run' in sys.argv:
        out, peak = verify(source)
        report = f'{header}\ncompiler sha256 {digest((LEAN/"bin/lean").read_bytes())}\n-j1 -M512 | RSS guard 1024 MiB | child peak {peak:.1f} MiB\n' + out
    else:
        report = REPORT.read_text()
        require(report.splitlines()[0] == header, 'standalone source has changed')
        require(report.splitlines()[1] == 'compiler sha256 ' + digest((LEAN/'bin/lean').read_bytes()),'compiler has changed')
    results = report.splitlines()[3:]
    good = ["'" + name + "' does not depend on any axioms" for name in expected]
    if results != good:
        print('\n'.join(x for x in results if x not in good)[:1300])
        raise ValueError('audit output differs from expected, see diagnostics')
    if '--run' in sys.argv:
        REPORT.write_text(report)
    publish(source, expected, '--run' in sys.argv or '--export' in sys.argv)
    print(len(good), 'empty axiom lists in the standalone check. No imported project binaries.')

if __name__ == '__main__':
    try:
        main()
    except (guard.Stopped, OSError, subprocess.SubprocessError) as e:
        print('Guarded check stopped.', e, file=sys.stderr)
        sys.exit(75)
