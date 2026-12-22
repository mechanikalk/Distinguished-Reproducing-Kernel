"""Check the internal abc identification, inspect a declaration or repeat the kernel replay."""
import argparse
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'audit'))
from runner import compile_all, require, sha

NS = ('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.'
      'Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.')
ANCHOR = NS + 'polar_select'
LOCAL = NS + 'InternalAbc.'
ENTRY = LOCAL + 'abc_return'
MODEL = LOCAL + 'abc_model'
MODULES = {
    'CountImages': ['Basis'], 'Multiplicity': ['CountImages'], 'Radical': ['Multiplicity'],
    'UnitGap': ['Radical'], 'Column': ['UnitGap'], 'Height': ['Column'],
    'Nine': ['Height'], 'Conclusion': ['Nine'],
}
# Sorted full rows from the locked direct-kernel ledger at 4fe8bb34e.
LOCK = 'adb9fe4c2e12308887e485dead9cd3ae0c82e789a7ed72f0761b39c35de41219'
TERMS = '23ae8d7c7a5b62598b1e46f086d20dd0411b34dc7053f69391c230048549a6fe'
LEDGER = 'f04364f03a371b5ed7142c29ec0055390529fda3f59350d4d7584041c8bff77a'


def closure(data, name):
    reached, stack = set(), [name]
    while stack:
        n = stack.pop()
        if n not in reached:
            require(n in data, 'Missing dependency ' + n)
            reached.add(n)
            stack.extend(data[n][3])
    return reached


def sources(root):
    expected = {m + '.lean' for m in MODULES} | {'audit/Load.lean', 'audit/Replay.lean'}
    actual = {str(p.relative_to(root)) for p in root.rglob('*.lean')
              if p.relative_to(root).parts[0] not in {'.git', '.build'}}
    require(actual == expected, 'Unexpected Lean files ' + str(actual ^ expected))
    names = set()
    for module, imports in MODULES.items():
        text = (root / (module + '.lean')).read_text()
        header = ''.join('import ' + i + '\n' for i in imports)
        require(text.startswith(header + '\nset_option autoImplicit false') and
                re.findall(r'^\s*import[ \t]+([^\n]+)$', text, re.M) == imports, 'Changed imports in ' + module)
        written = re.findall(r'^(?:theorem|def) (\w+)', text, re.M)
        require(written == re.findall(r'^#print axioms (\w+)$', text, re.M),
                'Check the axiom reports in ' + module)
        require(not re.search(r'\b(axiom|sorryAx|sorry|admit|unsafe|partial|opaque|Classical|'
                              r'classical|propext|Quot|Nat|Int|OfNat|Float|Mathlib|postulate|noncomputable)\b', text),
                'Forbidden supplier in ' + module)
        require(len(set(written)) == len(written) and all(LOCAL + n not in names for n in written),
                'Duplicate declaration in ' + module)
        names.update(LOCAL + name for name in written)
    return names


def verify(ledger, names):
    rows, records, stats, bodies, local = ledger
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(all(r[1] in {'theorem','definition','inductive','constructor','recursor'}
                and set(r[4]) <= set(r[3]) for r in rows), 'Unsupported kind or bad references')
    theorems = {n for n in data if data[n][1] == 'theorem'}
    require(len(data) == len(rows) and set(args) == theorems and len(args) == len(records),
            'Duplicate entry or missing theorem record')
    require(set(dict(bodies)) == {n for n in data if data[n][1] == 'definition'},
            'Incomplete definitions')
    model = closure(data, MODEL)
    general = closure(data, ENTRY)
    require(model == set(data) and names == set(local), 'Unreachable or unexpected declaration')
    require(names - {MODEL} <= general, 'Local proof only used by example')
    require({ENTRY, NS+'polar_closed', NS+'polar_recover'} <= set(data[MODEL][3]) and
            NS+'polar_closed' not in general and not args[MODEL], 'Check closed example separation')
    original = closure(data, ANCHOR)
    locked = sorted(data[n] for n in original)
    digest = sha(json.dumps(locked, ensure_ascii=False, separators=(',', ':')).encode())
    require(len(original) == 3266 and digest == LOCK, 'Changed selection dependency')
    require(all(n.startswith(('Concise.', 'Contact.')) and data[n][1] in ('theorem','definition')
                for n in general - original), 'New host dependency or primitive')
    require(all(n.split('.')[0] not in {'Nat','OfNat','HAdd','HMul','Add','Mul'} and
                not n.startswith('Concise.FieldModel.') for n in general), 'Arithmetic supplier')
    require(all(n in names or not n.startswith(LOCAL) for n in model), 'Missing local source')
    require(all(n.split('.')[-1] not in {'sorryAx', 'propext', 'choice', 'sound'}
                for n in model), 'Unsupported proof rule')
    given, sep, _ = data[ANCHOR][2].partition(' →\n    (∃ e, Q e e)')
    require(sep and args[ENTRY] == args[ANCHOR] and len(args[ENTRY]) == 3 and
            ' '.join(data[ENTRY][2].split()).startswith(' '.join(given.split()) + ' → ') and
            ANCHOR in data[ENTRY][3], 'Changed premises')
    require(stats[:2] == [len(general), len(general & theorems)] and
            stats[3:5] == [len(model), len(theorems)], 'Incorrect replay counts')
    require(stats[2] == 13 and stats[5] == 58, 'Generated recursors changed')
    require(len(model - names) == 6552, 'Predecessor set changed')
    return data


def reference(root, ledger):
    """Also run the original lock in a supplied checkout of the abc branch."""
    sys.path.insert(0, str(root.resolve() / 'audit'))
    import datum_lock as lock
    rows, records, _, _, local = ledger
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    lock.validate(data, args, [ENTRY])
    lock.no_new_foundation(data, [ENTRY])
    for module in MODULES:
        lock.local_header((ROOT / (module + '.lean')).read_text(), set(MODULES) | {'Basis'})
    require(lock.kernel_probe([ENTRY]).strip() in (ROOT / 'audit/Replay.lean').read_text(),
            'Changed binder probe')
    path = root / 'verification/abc/kernel.json.gz'
    raw = gzip.decompress(path.read_bytes())
    require(sha(raw) == '2c6f647bdfd3065a2bc9e54500c27e98e9f9cb295434d4c7970be4786ece4cf1',
            'Use the published abc ledger at 71d87c134')
    prior, before, *_ = json.loads(raw)
    earlier = {r[0]: r for r in prior}
    statements = {r[0]: r for r in before}
    inherited = set(data) - set(local)
    for n in inherited:
        require(n in earlier and data[n][1] == earlier[n][1] and data[n][3:] == earlier[n][3:],
                'Supplier changed at ' + n)
    for n in closure(data, ENTRY) & inherited:
        require(data[n] == earlier[n], 'General statement changed at ' + n)
    for r in records:
        if r[0] in inherited:
            require(statements[r[0]] == r, 'Supplier binder mismatch at ' + r[0])
    print('Upstream source lock, selection graph, telescope and inherited dependencies match.')


def named_records(data, names):
    """Lean can share compiler-generated matchers across declarations in a module."""
    def direct(n, pending):
        require(n not in pending, 'Cyclic matcher')
        deps = set()
        for d in data[n][3]:
            if generated(d):
                require(data[d][1] == 'definition', 'Unexpected matcher')
                deps.update(direct(d, pending | {n}))
            else:
                deps.add(d)
        return deps

    def generated(n):
        return re.search(r'\.match_\d+$', n) is not None

    return {n: [*data[n][:3], sorted(direct(n, set())), data[n][4]]
            for n in names if not generated(n)}


def compare_main(ledger):
    """Check shared general statements against sibling ledgers without importing sibling proofs."""
    rows, records, *_ = ledger
    data = {r[0]: r for r in rows}
    args = {r[0]: r for r in records}
    general = named_records(data, closure(data, ENTRY))
    selected = named_records(data, closure(data, ANCHOR))
    for package in ('verification/reciprocal-return', 'verification/adjoint-return', 'particle-return/verification'):
        path = ROOT.parent / package / 'kernel.json.gz'
        prior, before, *_ = json.loads(gzip.decompress(path.read_bytes()))
        earlier = {r[0]: r for r in prior}
        previous = {r[0]: r for r in before}
        require(named_records(earlier, closure(earlier, ANCHOR)) == selected, 'Selection changed in ' + package)
        shared = named_records(earlier, general.keys() & earlier.keys())
        for n in shared:
            require(general[n] == shared[n] and args.get(n) == previous.get(n), 'Mismatch at ' + n)
        print(package, 'matched', len(shared), 'named declarations, including', len(shared.keys() & args.keys()), 'theorems.')


def saved():
    pins = json.loads((ROOT / 'support/files.json').read_text())
    required = {m + '.lean' for m in MODULES} | {'lean-toolchain', 'audit/runner.py',
                'audit/lean_guard.py', 'audit/Replay.lean', 'audit/Load.lean'}
    require(set(pins) == required, 'Incomplete source inventory')
    for name, digest in pins.items():
        require(sha((ROOT / name).read_bytes()) == digest, 'Changed file ' + name)
    archive = (ROOT / 'support/terms.gz').read_bytes()
    require(sha(archive) == TERMS, 'Changed inherited terms')
    raw = gzip.decompress((ROOT / 'support/ledger.json.gz').read_bytes())
    require(sha(raw) == LEDGER, 'Changed saved inventory')
    ledger = json.loads(raw)
    verify(ledger, sources(ROOT))
    return archive, ledger


def replay(archive):
    # No upstream checkout, local cache or inherited search path.
    with tempfile.TemporaryDirectory(prefix='abc-internal-') as tmp:
        stage = Path(tmp).resolve()
        (stage / 'terms').write_bytes(gzip.decompress(archive))
        modules = {'Basis': 'audit/Load', **{m: m for m in MODULES}, 'Replay': 'audit/Replay'}
        for module, source in modules.items():
            shutil.copyfile(ROOT / (source + '.lean'), stage / (module + '.lean'))
        previous = Path.cwd()
        old_path = os.environ.get('LEAN_PATH')
        try:
            os.chdir(stage)
            os.environ['LEAN_PATH'] = str(stage)
            compile_all(modules)
            raw = (stage / 'audit.json').read_bytes()
            verify(json.loads(raw), sources(ROOT))
            require(sha(raw) == LEDGER, 'Replay differed from the frozen ledger')
        finally:
            os.chdir(previous)
            if old_path is None:
                os.environ.pop('LEAN_PATH', None)
            else:
                os.environ['LEAN_PATH'] = old_path


def compact(text):
    for prefix in (LOCAL, NS, NS[:-3], NS.split('Joint.')[0], NS.split('Polar.')[0],
                   NS.split('OrbitPlane.')[0], NS.split('Profile.')[0], 'Concise.NativeIncidencePlane.'):
        text = text.replace(prefix, '')
    return re.sub(r'[ \n]+', ' ', text)


def show(ledger, query):
    import textwrap
    rows, _, _, bodies, _ = ledger
    hits = [r for r in rows if r[0] == query or r[0].endswith('.' + query)]
    require(hits, 'Unknown declaration ' + query)
    for name, kind, signature, deps, _ in hits:
        print(name, '(' + kind + ')')
        print(textwrap.fill(compact(signature), 100))
        if name in dict(bodies):
            print(textwrap.fill(':= ' + compact(dict(bodies)[name]), 100))
        print(textwrap.fill('Direct dependencies  ' + ' '.join(compact(n) for n in deps), 100))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--show', metavar='NAME', nargs='+', help='inspect definitions or theorem signatures')
    parser.add_argument('--reference', type=Path, help='also compare to the original concise-ch2-cp2-rh directory')
    parser.add_argument('--compare-main', action='store_true', help='compare the three sibling ledgers on main')
    parser.add_argument('--replay', action='store_true', help='build from scratch with guarded Lean')
    args = parser.parse_args()
    archive, ledger = saved()
    a, b, _, c, d, _ = ledger[2]
    print(f'Saved inventory passed. All {len(ledger[4])} local declarations are reached.')
    print(f'General proof {a} declarations ({b} theorems). With example {c} ({d} theorems).')
    for name in args.show or []:
        show(ledger, name)
    if args.reference:
        reference(args.reference, ledger)
    if args.compare_main:
        compare_main(ledger)
    if args.replay:
        replay(archive)
        print('Fresh replay matched the saved inventory.')


if __name__ == '__main__':
    main()
