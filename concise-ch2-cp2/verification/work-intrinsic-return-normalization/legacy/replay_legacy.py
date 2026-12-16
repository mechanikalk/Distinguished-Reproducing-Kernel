"""Elaborate the archived search proofs and the new record obstruction, then replay all roots in a new empty environment."""
import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V = HERE.parent.parent
PAIR = V / 'work-intrinsic-paired-recovery'
UP = V / 'work-intrinsic-script-limits'
BASE = V.parent
LEAN = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
STATE = 'b3d79663c057511e5f663ccfad45c394d8721ef7d550f7de31e00924a576f51d'
PIN = 'd693e9b068fd6f931b9b995c29a4664098dd09ea3da4e92c4aa8408865051a52'
LOCAL = '5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
PROMISES = ('verified-bit', 'first-step and all radial fixed-state', 'finite-depth')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1) + '\n'


def baseline():
    z = (HERE.parent / 'ReturnGeo.zip').read_bytes()
    require(sha(z)==PIN,'parent')
    for directory, child in [('return-geometry','ReturnRigid'),('return-rigidity','ReturnBasis'),
        ('return-basis','DualChart'),('dual-chart','RadialGrowth'),('radial-growth','IntrinsicRows'),
        ('row-recovery','SymmetryCore'),('symmetry-core','SymmetryTrack'),('symmetry-track','BinaryReturn'),
        ('binary-return','RelationalSymmetry'),('relational-symmetry','ObservedReturn'),('observed-return','StateExtension')]:
        with zipfile.ZipFile(io.BytesIO(z)) as pkg:
            prefix='work-intrinsic-'+directory+'/'
            if directory=='observed-return':
                previous=pkg.read(prefix+'search/Unique.lean').decode()
            z=pkg.read(prefix+child+'.zip')
    require(sha(z)==STATE,'StateExtension.zip')
    with zipfile.ZipFile(io.BytesIO(z)) as state:
        history = json.loads(state.read('work-intrinsic-state-extension/state-history.json'))['classes']
        targets = sorted(n for n, c in history.items() if c == 'open_search')
        require(targets == ['Concise.ConstructiveScope.complete','Concise.ConstructiveScope.derivation'], 'targets')
        raw = state.read('work-intrinsic-state-extension/GrowthClosure.zip')
    with zipfile.ZipFile(io.BytesIO(raw)) as growth:
        raw = growth.read('work-intrinsic-growth-closure/PairExpansion.zip')
    with zipfile.ZipFile(io.BytesIO(raw)) as expansion:
        finite = expansion.read('work-intrinsic-pair-expansion/scope/Finite.txt').decode()
        raw = expansion.read('work-intrinsic-pair-expansion/LocalReturn.zip')
    require(sha(raw) == LOCAL, 'LocalReturn.zip')
    with zipfile.ZipFile(io.BytesIO(raw)) as local:
        archive = local.read('work-intrinsic-local-return/MotionFrame.zip')
    with zipfile.ZipFile(io.BytesIO(archive)) as frame:
        scope = frame.read('work-intrinsic-motion-frame/replace/Scope.lean').decode()
        archive = frame.read('work-intrinsic-motion-frame/PairedRecovery.zip')
    with zipfile.ZipFile(io.BytesIO(archive)) as pair:
        def read(name):
            return pair.read('work-intrinsic-paired-recovery/' + name)
        template = read('legacy/legacy-input.txt').decode()
        pins = json.loads(read('legacy/legacy-pins.json'))
        require(sha(read('energy/energy-input.txt')) == pins.pop('../energy/energy-input.txt'), 'old input')
        excluded = read('forbidden.txt').decode().split()
        old = set(json.loads(read('remaining-axioms.json'))['rows'])
        modules = {n.split('/')[-1]: sha(pair.read(n)) for n in pair.namelist()
                   if n.count('/') == 1 and n.endswith('.lean')}
    scope += '\n' + finite + "\n" + previous
    src = (HERE / 'Record.lean').read_text()
    require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern|import)\b', src), 'unique search source')
    ns, = re.findall(r'^namespace (\S+)$', src, re.M)
    roots = {ns + '.' + name: ('definition' if kind == 'def' else kind)
             for kind, name in re.findall(r'^(theorem|def|inductive) (scBound_\w+)', src, re.M)}
    require(len(roots) >= 5 and list(roots) ==
            [ns + '.' + name for name in re.findall(r'^#print axioms (\S+)$', src, re.M)], 'owned declarations')
    return dict(targets=targets, scope=scope, template=template, pins=pins, excluded=excluded, modules=modules,
                old=old, ns=ns, roots=roots, source=src)


def make_source(p):
    template = p['template']
    audit = template[template.index('/-! Construct a new'):]
    root = p['ns'] + '.scBound_obstruction'

    names = ', '.join(chr(96) + n for n in sorted(p['roots']))
    owners = '    if [' + names + '].any (fun t => t.isPrefixOf n) then some ' + chr(96) + 'RecordLimit else\n' + \
             '    if (' + chr(96) + 'Concise.ConstructiveScope).isPrefixOf n then some ' + chr(96) + 'ArchivedScope else\n' + \
             '    some ' + chr(96) + 'RecordLimitGenerated'
    audit = re.sub(r'    if \[.Concise\.NativeIncidenceDiagram\..*\n  return env.header', owners + '\n  return env.header', audit)
    audit = re.sub(r'private def directRoot := .*', 'private def directRoot := ' + chr(96) + root, audit)
    audit = re.sub(r'  let names : Array Name := #[^\n]+', '  let names : Array Name := #[' + names + ']', audit)
    audit = audit.replace('proofs.size == 320 && types.size == 320', f"proofs.size == {list(p['roots'].values()).count('theorem')} && types.size == {len(p['roots'])}")
    audit = audit.replace('  let (legacy, legacyOwners) ← collectChecked env types.keys blocked false',
                         '  let (legacy, legacyOwners) ← collectChecked env types.keys blocked true')
    audit = audit.replace('    if m.toString.startsWith "Drk" || m.toString.startsWith "Mathlib" then',
                          '    if ["Drk","Mathlib","Batteries"].any (fun lib => m.toString.startsWith lib) then')
    comparison = """
  let mut targets := #[]
  for (original,statement) in [(`Concise.ConstructiveScope.complete, `Concise.ConstructiveScope.scOne_complete),
      (`Concise.ConstructiveScope.derivation, `Concise.ConstructiveScope.scOne_derivation)] do
    let some (.thmInfo th) := env.checked.get.find? original | throwError "Missing {original}"
    let some (.defnInfo ty) := env.checked.get.find? statement | throwError "Missing {statement}"
    unless th.levelParams == ty.levelParams && th.type == ty.value do
      throwError "Legacy binder mismatch at {original}"
    targets := targets.push (toJson #[toJson original.toString, toJson statement.toString,
      toJson (toString (repr th.type))])
  IO.println "Checked exact historical types for derivation and complete"
"""
    audit = audit.replace('  let mods := (names.filterMap', comparison + '  let mods := (names.filterMap')
    audit = audit.replace('("rows", Json.arr rows)', '("targets", Json.arr targets), ("rows", Json.arr rows)')
    audit = audit.replace('LEGACY_REPORT', 'SEARCH_REPORT')
    head = 'import PairedRecoverEntry\nimport Lean\n'
    return head + p['scope'] + '\n' + p['source'] + '\n' + audit


def run(src, p):
    for path, digest in p['pins'].items():
        require(sha((V / "work-intrinsic-observed-return/search" / path).read_bytes()) == digest, 'archived file ' + path)
    for path, digest in p['modules'].items():
        require(sha((PAIR / path).read_bytes()) == digest, 'archived module ' + path)
    old = json.loads((V / 'concise-audit.json').read_bytes())
    for path, digest in old['source_sha256'].items():
        require(sha((BASE / path).read_bytes()) == digest, 'prior source ' + path)
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    libs = [PAIR, BASE / '.lake/build/lib/lean']
    libs.extend(d / '.lake/build/lib/lean' for d in sorted((BASE / '.lake/packages').iterdir())
                if (d / '.lake/build/lib/lean').is_dir())
    paths = [str(p) for p in libs] + [str(UP), (UP / 'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(LEAN), LEAN_NUM_THREADS='1', LEAN_PATH=':'.join(paths))
    ret = subprocess.run([str(LEAN / 'bin/lean'), '-s', '131072', '-DwarningAsError=true', '--stdin'],
                         input=src, cwd=UP, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if ret.returncode:
        print('\n'.join(x for x in ret.stdout.splitlines() if 'error' in x)[:2100])
        print(ret.stdout[-1800:])
    ret.check_returncode()
    return ret.stdout


def parse(text, p, out):
    log = []
    reports = []
    clean = []
    for line in out.splitlines():
        if line.startswith('SEARCH_REPORT '):
            reports.append(json.loads(line[len('SEARCH_REPORT '):]))
        elif line.startswith("'Concise."):
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            require(match, line[:350])
            clean.append(match[1])
        elif line.strip():
            log.append(line)
    earlier = ['Concise.ConstructiveScope.' + n
               for n in re.findall(r'^#print axioms (\S+)$', p['scope'], re.M)]
    require(clean == earlier + list(p['roots']), 'explicit axiom checks')
    a, = reports
    require('Corrupted proof rejected' in log, 'negative control')
    memberships = [l for l in log if ' memberships each ' in l]
    a.update(newly_proved=[], control_rejected=True, archive=PIN, input_sha256=sha(text.encode()),
             sources={f: sha((HERE / f).read_bytes()) for f in ('Record.lean', 'replay_legacy.py')},
             checked_by_print=clean, memberships=memberships)
    return {'legacy-input.txt': text, 'legacy-replay.log': '\n'.join(log)+'\n', 'legacy-audit.json': dump(a)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    prior = baseline()
    text = make_source(prior)
    print('Record obstruction input', sha(text.encode()), flush=True)
    results = parse(text, prior, run(text, prior))
    print(results['legacy-replay.log'], end='')
    for f, body in results.items():
        if args.save:
            (HERE / f).write_text(body)
        else:
            require((HERE / f).read_text() == body, 'changed saved evidence ' + f)
