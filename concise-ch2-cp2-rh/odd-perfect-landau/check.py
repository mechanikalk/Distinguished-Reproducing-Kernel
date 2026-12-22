"""Check the divisor and column readings, inspect a declaration or repeat the kernel replay."""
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
from runner import compile_modules, require, sha
from boundary import check_routes, local_header, no_new_foundation

NS = ('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.'
      'Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.')
ANCHOR = NS + 'polar_select'
ENTRY = NS + 'internal_return'
MODEL = NS + 'internal_model'
MODULES = {
    'Images': ['Basis'],
    'Remainders': ['Images'],
    'Multiplicities': ['Remainders'],
    'DivisorReadings': ['Remainders'],
    'OddReadings': ['DivisorReadings'],
    'TurnRoots': ['DivisorReadings'],
    'PairedRoots': ['Multiplicities', 'OddReadings', 'TurnRoots'],
    'OddScan': ['PairedRoots'],
    'NormDivisors': ['OddScan'],
    'FactorScan': ['NormDivisors'],
    'Complement': ['FactorScan'],
    'FirstMarks': ['FactorScan'],
    'SplitWitness': ['Complement', 'FirstMarks'],
    'Completion': ['SplitWitness'],
    'RepeatedPrime': ['SplitWitness'],
    'Paths': ['Basis'],
    'PathSums': ['RepeatedPrime', 'Paths'],
    'TwoFaces': ['SplitWitness'],
    'FirstReturns': ['TwoFaces'],
    'BothTables': ['PathSums', 'FirstReturns'],
    'LaterReturns': ['BothTables'],
    'Conclusion': ['Completion', 'LaterReturns'],
}
# Sorted full rows from the locked direct-kernel ledger at 4fe8bb34e.
LOCK = 'adb9fe4c2e12308887e485dead9cd3ae0c82e789a7ed72f0761b39c35de41219'
TERMS = 'c4b0ce5668b1ef86558c0e50e1d63d385358004d956a57b9e2acd0af4a25fbed'
LEDGER = '4236b6f190707ce98a5797fd26f40a481685f322c9bf913573b82d8510c138f1'
FILES = '281c2ef3bf44b85a50e9173f301bbb8c5d6c056dc83d1662e3ad378d89d91918'
CLAIMS = '4fd33af2974ecd382b74eb102139e707af05d4c1f6735f12fce33d410de41607'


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
        local_header(text, imports, module)
        written = re.findall(r'^(?:theorem|def) (\w+)', text, re.M)
        require(written == re.findall(r'^#print axioms (\w+)$', text, re.M),
                'Check the axiom reports in ' + module)
        require(written and len(set(written)) == len(written) and
                not any(NS + name in names for name in written), 'Duplicate or empty module')
        names.update(NS + name for name in written)
    return names


def public_claims(data, bodies):
    # Preserve the conclusions and the definitions they unfold to. In particular
    # an implication cannot replace either direction of an equivalence.
    statements = [data[n][2] for n in (ENTRY, MODEL)]
    definitions = dict(bodies)
    for n in ('InternalReadings', 'DivisorRows', 'FirstImages', 'LaterImages',
              'ColumnReadings', 'PathReadings', 'PairedReadings', 'PrimeNormTests',
              'OPColumnReturn', 'OPFirstRow', 'OPAheadNext', 'CountPrime',
              'DivisorRead', 'OPCompactMark', 'OPPartnerMark'):
        statements.append(definitions[NS + n])
    return sha(json.dumps(statements, ensure_ascii=False).encode())


def verify(ledger, names):
    rows, records, stats, bodies, local = ledger
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    theorems = {n for n in data if data[n][1] == 'theorem'}
    require(len(data) == len(rows) and set(args) == theorems and len(args) == len(records),
            'Duplicate entry or missing theorem record')
    require(len(dict(bodies)) == len(bodies) and set(dict(bodies)) == {n for n in data if data[n][1] == 'definition'},
            'Incomplete definitions')
    require(all(r[1] in {'theorem','definition','inductive','constructor','recursor'}
                and set(r[4]) <= set(r[3]) for r in rows), 'Unsupported kind or bad references')
    model = closure(data, MODEL)
    general = closure(data, ENTRY)
    require(model == set(data) and names == set(local) and len(local) == len(names), 'Unreachable or unexpected declaration')
    require(names - {MODEL} <= general, 'Local proof only used by example')
    require({ENTRY, NS+'polar_closed', NS+'polar_recover'} <= set(data[MODEL][3]) and
            NS+'polar_closed' not in general and not args[MODEL], 'Check closed example separation')
    original = closure(data, ANCHOR)
    locked = sorted(data[n] for n in original)
    digest = sha(json.dumps(locked, ensure_ascii=False, separators=(',', ':')).encode())
    require(len(original) == 3266 and digest == LOCK, 'Changed selection dependency')
    no_new_foundation(data, original, general)
    only_model = model - general - {MODEL}
    require(only_model <= closure(data, NS+'polar_closed'),
            'Premise outside the closed selection witness')
    require(len(model - names) == 6653, 'Unexpected supplier count')
    check_routes(data, NS, closure)
    given, sep, _ = data[ANCHOR][2].partition(' →\n    (∃ e, Q e e)')
    require(sep and args[ENTRY] == args[ANCHOR] and len(args[ENTRY]) == 3 and
            ' '.join(data[ENTRY][2].split()).startswith(' '.join(given.split()) + ' → ') and
            ANCHOR in data[ENTRY][3], 'Changed premises')
    require(public_claims(data, bodies) == CLAIMS, 'Changed public claim')
    require(stats[:2] == [len(general), len(general & theorems)] and
            stats[3:5] == [len(model), len(theorems)], 'Incorrect replay counts')
    for scope, extra in [(general, stats[2]), (model, stats[5])]:
        require(extra == len({n + '.rec' for n in scope if data[n][1] == 'inductive'} - scope),
                'Incorrect recursor count')
    return data


def saved():
    manifest = (ROOT / 'support/files.json').read_bytes()
    require(sha(manifest) == FILES, 'Changed source manifest')
    for name, digest in json.loads(manifest).items():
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
    with tempfile.TemporaryDirectory(prefix='row-readings-') as tmp:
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
            compile_modules(modules)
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
    for prefix in (NS, NS[:-3], NS.split('Joint.')[0], NS.split('Polar.')[0],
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
    parser.add_argument('--compare', action='store_true', help='compare original Git sources and ledgers')
    parser.add_argument('--replay', action='store_true', help='build from scratch with guarded Lean')
    args = parser.parse_args()
    archive, ledger = saved()
    a, b, _, c, d, _ = ledger[2]
    print(f'Saved inventory passed. All {len(ledger[4])} local declarations are reached.')
    print(f'General proof {a} declarations ({b} theorems). With example {c} ({d} theorems).')
    for name in args.show or []:
        show(ledger, name)
    if args.compare:
        from provenance import compare
        compare(ledger, NS, ANCHOR, closure)
    if args.replay:
        replay(archive)
        print('Fresh replay matched the saved inventory.')


if __name__ == '__main__':
    main()
