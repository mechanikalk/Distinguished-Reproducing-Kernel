"""Optional provenance check against the two locally available Git commits."""
import gzip
import json
import re
import subprocess
from pathlib import Path

from runner import require, sha

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = '4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69'
VERIFIED = 'fe8b724b12f5a8f1963a34989a81b03f012052b8'


def snapshot(revision, paths):
    """Read only the named Git blobs. No checkout, remote or Lean build."""
    names = [f'{revision}:concise-ch2-cp2-rh/{path}\n' for path in paths]
    result = subprocess.run(['git', 'cat-file', '--batch'], cwd=ROOT,
                            input=''.join(names).encode(), stdout=subprocess.PIPE, check=True)
    data, start = result.stdout, 0
    for path in paths:
        line = data.index(b'\n', start)
        header = data[start:line].split()
        require(len(header) == 3 and header[1] == b'blob', 'Missing source ' + path)
        start = line + 1
        end = start + int(header[2])
        yield path, data[start:end]
        start = end + 1
    require(start == len(data), 'Unexpected Git response')


def compare(ledger, ns, anchor, closure):
    inputs = dict(snapshot(REFERENCE, ['verification/exact-line/direct-kernel.json.gz']))
    prior = json.loads(gzip.decompress(next(iter(inputs.values()))))
    pinned = {r[0]: r for r in prior[0]}
    current = {r[0]: r for r in ledger[0]}
    original = closure(pinned, anchor)
    require(original == closure(current, anchor) and all(current[n] == pinned[n] for n in original),
            'Changed selection graph')
    paths = json.loads((ROOT / 'support/origins.json').read_text())
    old = dict(snapshot(VERIFIED, ['verification/odd-perfect-landau/kernel.json.gz',
                                   'verification/odd-perfect-landau/summary.json',
                                   *sorted(set(paths.values()))]))
    saved = json.loads(old.pop('verification/odd-perfect-landau/summary.json'))
    raw = gzip.decompress(old.pop('verification/odd-perfect-landau/kernel.json.gz'))
    require(sha(raw) == saved['kernel_sha256'], 'Wrong source ledger')
    for path, source in old.items():
        require(sha(source) == saved['sources'][path], 'Unrecorded source ' + path)
    before = json.loads(raw)
    known = {r[0]: r for r in before[0]}
    args = {r[0]: r[1:] for r in before[1]}
    new_args = {r[0]: r[1:] for r in ledger[1]}
    # Standalone pretty printing can expand notation in model statements.
    # Compare kinds, type and value dependencies, and theorem telescopes.
    # The original lemma returned two scans. All six consumers selected
    # only its divisor reading. Undo just this specialization for comparison.
    callers = {ns + name for name in (
        'op_chain_product', 'op_even_source', 'op_geometric', 'op_minus_power',
        'op_power_residue', 'op_square_terms')}
    adapted = set()
    copied = set(current) - set(ledger[4])
    for path in ROOT.glob('*.lean'):
        if path.name == 'Conclusion.lean':
            continue
        source = path.read_text()
        for match in re.finditer(r'^(?:theorem|def) (\w+).*?(?=\n(?:\n(?:/--|theorem |def |end$)|'
                                 r'variable |#print ))', source, re.M | re.S):
            name = match[1]
            if name == 'divisor_read_unit':
                continue
            proof = match[0].rstrip()
            if ns + name in callers:
                require(proof.count('(divisor_read_unit w)') == 1, 'Changed unit call ' + name)
                proof = proof.replace('(divisor_read_unit w)', '(readings_unit w).1')
                adapted.add(ns + name)
            require(name in paths and proof in old[paths[name]].decode(),
                    'Changed original proof ' + name)
            copied.add(ns + name)
    require(adapted == callers, 'Unexpected set of unit calls')
    require(copied & set(ledger[4]) == {ns + n for n in paths}, 'Missing original declarations')
    for n in copied:
        require(n in known and current[n][:2] == known[n][:2] and current[n][4] == known[n][4],
                'Changed kind or type dependencies ' + n)
        if n in callers:
            prior = set(known[n][3])
            actual = set(current[n][3])
            require(actual - prior == {ns + 'divisor_read_unit'} and
                    prior - actual == {ns + 'readings_unit', ns + 'CountTotient'},
                    'Unexpected change to unit dependencies ' + n)
        else:
            require(current[n][3] == known[n][3], 'Changed dependency graph ' + n)
        require(new_args.get(n) == args.get(n), 'Changed binder dependencies ' + n)
    print(f'Matched all {len(original)} selection rows, {len(paths)} source declarations '
          f'and {len(copied)} dependency records with {len(adapted)} specialized unit calls.')
