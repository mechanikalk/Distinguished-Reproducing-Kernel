"""Check the separate Init-only scalar proof against the original statements."""
import csv
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from verify_exact import HERE, ROOT, LEAN, NS, digest, guard, require, verify


def read_source():
    source = (HERE / 'standalone/Actions.lean').read_text()
    require(len(source.encode()) < 32000, 'unexpected size')
    require(re.findall(r'^import (.*)$', source, re.M) == ['Init'], 'imports')
    require(not re.search(r'\b(?:sorry|admit|axiom|noncomputable|unsafe|native_decide|run_cmd|extern|partial|implemented_by)\b|#(?:eval|reduce)', source), 'unexpected directive')
    with (ROOT / 'paths/declarations.tsv').open() as f:
        rows = [r for r in csv.DictReader(f, delimiter='\t') if r['action_algebra'] == '1']
    roots = [HERE] + [Path(p) for p in (ROOT/'lean_path.txt').read_text().strip().split(':')]
    names = []
    fresh = ['axis_zero', 'axis_blank', 'axis_direction', 'axis_product_iff', 'axis_product_laws']
    for kind, name in re.findall(r'^(def|theorem) (\w+) ', source, re.M):
        if name in fresh:
            require(kind == 'theorem', name)
            names.append(NS + '.' + name)
            continue
        row, = [r for r in rows if r['name'].endswith('.' + name)]
        path = next(p for root in roots if (p := root / (row['module']+'.lean')).is_file())
        pattern = '^' + kind + ' ' + name + r' .*?(?=\n\n|\n#print|\nend )'
        original, = re.findall(pattern, path.read_text(), re.M | re.S)
        standalone, = re.findall(pattern, source, re.M | re.S)
        require(original == standalone, 'source differs for ' + name)
        names.append(row['name'])
    require(len(names) == len(set(names)) and names[-len(fresh):] == [NS + '.' + n for n in fresh], 'declaration list')
    require(re.findall(r'^#print axioms (.*)$', source, re.M) == names, 'audit order')
    # The lightweight proof and the simultaneous replay use the same
    # theorem blocks. Only the signed namespace convention adds hs_.
    signed = (HERE / 'SignedExactActions.lean').read_text()
    block = source[source.index('theorem axis_zero '):source.index('\nend Joint')].strip()
    moved = signed[signed.index('theorem hs_axis_zero '):signed.index('\n#print axioms')].strip()
    require(re.sub(r'\baxis_', 'hs_axis_', block) == moved, 'signed scalar proofs differ')
    return source, names


def main():
    require(sys.argv[1:] in [[], ['--run']], 'use --run or no arguments')
    source, names = read_source()
    path = HERE / 'standalone/actions-check.txt'
    header = ['source sha256 ' + digest(source.encode()),
              'compiler sha256 ' + digest((LEAN/'bin/lean').read_bytes())]
    run = '--run' in sys.argv
    if run:
        # A change of pressure or competing Lean job aborts this check.
        for _ in range(10):
            guard.check(os.getpid())
            time.sleep(1)
        out, peak = verify(source)
        report = header + [f'-j1 -M512 | RSS guard 1024 MiB | child peak {peak:.1f} MiB'] + out.splitlines()
    else:
        report = path.read_text().splitlines()
    require(report[:2] == header, 'source or compiler changed')
    match = re.fullmatch(r'-j1 -M512 \| RSS guard 1024 MiB \| child peak (\d+\.\d) MiB', report[2])
    require(match and 0 < float(match[1]) < 1024, 'missing or invalid memory record')
    require(report[3:] == [f"'{name}' does not depend on any axioms" for name in names], 'axiom inventory')
    if run:
        path.write_text('\n'.join(report) + '\n')
    print(len(names), 'empty axiom lists for the scalar proof.', report[2])


if __name__ == '__main__':
    try:
        main()
    except (guard.Stopped, OSError, subprocess.SubprocessError) as err:
        print('Guarded check stopped.', err, file=sys.stderr)
        sys.exit(75)
