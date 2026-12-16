"""Replay the visibility counterexample in a fresh trust-zero Lean kernel."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PREV = ROOT.parent / 'work-intrinsic-return-recurring-reading'
NS = ('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.'
      'Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.Twelve')
TARGET = NS + '.counterexample'
MODULES = [('ThirdLabTable', 'Concise.ThirdLab'),
           ('ThirdLabSymmetry', NS), ('ThirdLabCounter', NS)]
TICK = chr(96)


def require(test, message):
    if not test:
        raise SystemExit(message)


def assemble():
    # The compiler sees the local source texts, never their precompiled objects.
    src = 'import ReturnReadingCriterion\nimport Lean\n\n'
    roots = []
    local = []
    for module, namespace in MODULES:
        part = (ROOT / (module + '.lean')).read_text()
        decls = re.findall(r'^(?:theorem|def|inductive) (\w+)', part, flags=re.M)
        require(decls == re.findall(r'^#print axioms (\w+)', part, flags=re.M),
                'Declaration/report mismatch in ' + module)
        keys = [TICK + namespace + '.' + d for d in decls]
        roots.extend(keys)
        local.append('    if [' + ', '.join(keys) +
                     '].any (fun p => p.isPrefixOf (privateToUserName n)) then some '
                     + TICK + module + ' else\n')
        src += re.sub(r'^import .*\n', '', part, flags=re.M) + '\n'
    require(roots.count(TICK + TARGET) == 1 and len(roots) == len(set(roots)),
            'Expected unique counterexample and unique roots')

    # Reuse the upstream reduction checker and its denied-module list. Replace
    # upstream local names with our own. Imported owners come directly from Lean.
    text = (PREV / 'reading-input.txt').read_text()
    audit = text[text.index('/-! Construct a new'):]
    head = audit[:audit.index('  let names : Array Name := #[')]
    owner_start = head.index('    if [', head.index('private def source? '))
    owner_end = head.index('    none\n  return env.header.moduleNames', owner_start)
    head = head[:owner_start] + ''.join(local) + head[owner_end:]
    require(head.count('Joint.rdr_tower\n') == 1, 'Changed control declaration')
    src += head.replace('Joint.rdr_tower\n', 'Joint.Twelve.counterexample\n')
    src += '  let (input, _) ← collectChecked env [' + ', '.join(roots) + '] blocked true\n'
    src += audit[audit.index('  let proofNames := input.toList'):audit.index('  let mut entries := #[')]
    src += audit[audit.index('  let some (.thmInfo original)'):audit.index('  -- Rebuild the receipts')]
    src += '''
  IO.println s!"Counterexample replayed {input.size} declarations including {proofNames.length} proofs and generated {generated.length} recursors."
  IO.println ("COUNTER_NAMES " ++ (named input.keys).compress)
'''
    return src, roots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true', help='Refresh the three replay receipts')
    args = parser.parse_args()
    src, roots = assemble()
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        for f in [ROOT / 'lean.sh', ROOT / 'lean_path.txt', PREV / 'forbidden.txt']:
            shutil.copyfile(f, Path(folder) / f.name)
        run = subprocess.run(['sh', 'lean.sh', '-s', '131072', '--stdin'], cwd=folder,
                             input=src, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = run.stdout.splitlines()
    rows = [l.removeprefix('COUNTER_NAMES ') for l in lines if l.startswith('COUNTER_NAMES ')]
    log = ['Counterexample input ' + hashlib.sha256(src.encode()).hexdigest(),
           f'Local roots {len(roots)}'] + [l for l in lines if not l.startswith('COUNTER_NAMES ')]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l)[:3000])
    require(run.returncode == 0 and len(rows) == 1 and 'Corrupted proof rejected' in log,
            'Independent counterexample replay failed')
    names = json.loads(rows[0])
    for root in roots:
        require(root[1:] in names and "'" + root[1:] + "' does not depend on any axioms" in log,
                'Missing declaration or axiom report for ' + root)
    files = {'counter-input.txt': src, 'counter-replay.log': '\n'.join(log) + '\n',
             'counter-names.json': json.dumps(names, ensure_ascii=False, indent=2) + '\n'}
    for file, contents in files.items():
        if args.save:
            (ROOT / file).write_text(contents)
        else:
            require((ROOT / file).read_text() == contents, 'Replay differs in ' + file)


if __name__ == '__main__':
    main()

