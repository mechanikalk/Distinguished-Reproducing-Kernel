"""Elaborate archived Scope and new finite-row results together, then replay all roots in a new empty environment."""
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
PIN = '5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
PROMISES = ('verified-bit', 'first-step and all radial fixed-state', 'finite-depth')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1) + '\n'


def baseline():
    z = HERE.parent / 'LocalReturn.zip'
    require(sha(z.read_bytes()) == PIN, 'LocalReturn.zip')
    with zipfile.ZipFile(z) as local:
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
    src = (HERE / 'Finite.txt').read_text()
    require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern|import)\b', src), 'finite row source')
    ns, = re.findall(r'^namespace (\S+)$', src, re.M)
    roots = {ns + '.' + name: ('definition' if kind == 'def' else kind)
             for kind, name in re.findall(r'^(theorem|def|inductive) (scFin_\w+)', src, re.M)}
    require(len(roots) == 41 and list(roots) ==
            [ns + '.' + name for name in re.findall(r'^#print axioms (\S+)$', src, re.M)], 'owned declarations')
    return dict(scope=scope, template=template, pins=pins, excluded=excluded, modules=modules,
                old=old, ns=ns, roots=roots, source=src)


def make_source(p):
    template = p['template']
    audit = template[template.index('/-! Construct a new'):]
    root = p['ns'] + '.scFin_complete'

    names = ', '.join(chr(96) + n for n in sorted(p['roots']))
    owners = '    if [' + names + '].any (fun t => t.isPrefixOf n) then some ' + chr(96) + 'ScopeRows else\n' + \
             '    if (' + chr(96) + 'Concise.ConstructiveScope).isPrefixOf n then some ' + chr(96) + 'ArchivedScope else\n' + \
             '    some ' + chr(96) + 'ScopeRowsGenerated'
    audit = re.sub(r'    if \[.Concise\.NativeIncidenceDiagram\..*\n  return env.header', owners + '\n  return env.header', audit)
    audit = re.sub(r'private def directRoot := .*', 'private def directRoot := ' + chr(96) + root, audit)
    audit = re.sub(r'  let names : Array Name := #[^\n]+', '  let names : Array Name := #[' + names + ']', audit)
    audit = audit.replace('proofs.size == 320 && types.size == 320', 'proofs.size == 33 && types.size == 41')
    audit = audit.replace('  let (legacy, legacyOwners) ← collectChecked env types.keys blocked false',
                         '  let (legacy, legacyOwners) ← collectChecked env types.keys blocked true')
    audit = audit.replace('    if m.toString.startsWith "Drk" || m.toString.startsWith "Mathlib" then',
                          '    if ["Drk","Mathlib","Batteries"].any (fun lib => m.toString.startsWith lib) then')
    audit = audit.replace('LEGACY_REPORT', 'SCOPE_REPORT')
    head = 'import PairedRecoverEntry\nimport Lean\n'
    return head + p['scope'] + '\n' + p['source'] + '\n' + audit


def run(src, p):
    for path, digest in p['pins'].items():
        require(sha((HERE / path).read_bytes()) == digest, 'archived file ' + path)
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
        if line.startswith('SCOPE_REPORT '):
            reports.append(json.loads(line[len('SCOPE_REPORT '):]))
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
    a.update(control_rejected=True, archive=PIN, input_sha256=sha(text.encode()),
             sources={f: sha((HERE / f).read_bytes()) for f in ('Finite.txt', 'replay_scope.py')},
             checked_by_print=clean, memberships=memberships)
    return {'scope-input.txt': text, 'scope-replay.log': '\n'.join(log)+'\n', 'scope-audit.json': dump(a)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    prior = baseline()
    text = make_source(prior)
    print('Finite-row input', sha(text.encode()), flush=True)
    results = parse(text, prior, run(text, prior))
    print(results['scope-replay.log'], end='')
    for f, body in results.items():
        if args.save:
            (HERE / f).write_text(body)
        else:
            require((HERE / f).read_text() == body, 'changed saved evidence ' + f)
