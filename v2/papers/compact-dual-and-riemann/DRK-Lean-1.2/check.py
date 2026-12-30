"""Check and replay the DRK source distribution with one monitored Lean worker."""
import argparse
from collections import deque
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
TOOLCHAIN = 'leanprover/lean4:v4.29.1'
GENERAL = 'RecordReturn'
WITNESSES = 'Existence'
API = {
    'AuditCore': {'Lean.Elab.Command'},
    'ModelBaseNormalizer': {'Lean.Elab.Tactic.Basic', 'Lean.Meta.Tactic.Delta'},
    'ModelFieldNormalizer': {'Lean.Elab.Tactic.Basic', 'Lean.Meta.Tactic.Delta'},
}
EXPECTED = {
    'general': (3532, '75b9d13c49c7e950391d9a87bb9762460b4aee90d5f7139885499410ffb8c27a'),
    'full': (6729, '52d6639d29bf8a5618b6cc4fce8440b7a31f9cd1b12a2292c498effaeb50a7b1'),
}


def require(test, why):
    if not test:
        raise ValueError(why)


def distribution():
    files = {}
    for line in (HERE / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, filename = line.split('  ', 1)
        rel = Path(filename)
        require(not rel.is_absolute() and '..' not in rel.parts and filename not in files,
                'Invalid manifest path')
        path = HERE / rel
        require(not path.is_symlink() and path.is_file(), 'Missing file ' + filename)
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == digest, 'Changed file ' + filename)
        files[filename] = raw.decode('utf-8')
    require(files['lean-toolchain'].strip() == TOOLCHAIN, 'Unexpected compiler version')
    sources = {Path(k).stem: k for k in files if k.endswith('.lean')}
    require(len(sources) == sum(k.endswith('.lean') for k in files), 'Duplicate module')
    require(set(sources.values()) == {p.relative_to(HERE).as_posix() for p in HERE.rglob('*.lean')
                                      if '.lake' not in p.parts}, 'Missing or extra Lean source')
    return files, sources


def plan(files, sources):
    imports = {}
    for name, path in sources.items():
        text = files[path]
        deps = re.findall(r'^import (\S+)$', text, re.M)
        imports_written = [line for line in text.splitlines()
                           if re.match(r'^[ \t]*(?:(?:public|meta)\s+)*import\b', line)]
        require(imports_written == ['import ' + d for d in deps], 'Invalid import syntax in ' + name)
        header = re.split(r'^(?!import |\s*$)', text, maxsplit=1, flags=re.M)[0]
        require([s for s in header.splitlines() if s.strip()] == ['import ' + d for d in deps],
                'Unexpected import header in ' + name)
        require(set(deps) - sources.keys() == API.get(name, set()),
                'Unexpected library import in ' + name)
        local = [d for d in deps if d in sources]
        if path.startswith('proof/'):
            require(all(sources[d].startswith('proof/') for d in local),
                    'General argument imports a model or an audit tool in ' + name)
        if not path.startswith('audit/'):
            require(not any(sources[d].startswith('audit/') for d in local),
                    'Proof imports the auditor')
        imports[name] = local
    done, stack, ordered = set(), set(), []

    def visit(name):
        if name in done:
            return
        require(name not in stack, 'Import cycle at ' + name)
        stack.add(name)
        for dep in imports[name]:
            visit(dep)
        stack.remove(name)
        done.add(name)
        ordered.append(name)

    visit(GENERAL)
    require(done == {n for n, p in sources.items() if p.startswith('proof/')},
            'General entry point must use all and only the general sources')
    visit('GeneralReplay')
    first = list(ordered)
    require(all(sources[n].startswith(('proof/', 'audit/')) for n in first),
            'General replay depends on the existence example')
    visit(WITNESSES)
    visit('Replay')
    require(done == set(sources), 'Unrelated modules ' + str(set(sources) - done))
    return first, ordered


def find_lean():
    home = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    default = home / 'toolchains' / TOOLCHAIN.replace('/', '--').replace(':', '---') / 'bin/lean'
    path = Path(os.environ.get('DRK_LEAN', default)).expanduser().resolve()
    require(path.is_file() and path.name == 'lean' and os.access(path, os.X_OK),
            'Install Lean 4.29.1 or set DRK_LEAN to the path of the compiler.')
    return str(path)


def inventory(stage, label, sources):
    rows = json.loads((stage / (label + '.json')).read_bytes())
    expected_size, digest = EXPECTED[label]
    graph = {name: (kind, mod, sorted(ds)) for name, kind, mod, ds in rows}
    require(len(rows) == len(graph) == expected_size, 'Unexpected dependency count')
    for name, (kind, mod, deps) in graph.items():
        require(kind in {'theorem', 'definition', 'inductive', 'constructor', 'recursor'},
                'Forbidden declaration ' + name)
        if mod != 'Init' and not mod.startswith('Init.'):
            require(mod in sources and sources[mod].startswith(('proof/', 'existence/')),
                    'Unexpected supplier ' + mod)
            if label == 'general':
                require(sources[mod].startswith('proof/'), 'Example in main proof ' + name)
        require(all(d in graph for d in deps), 'Missing dependency of ' + name)
    raw = json.dumps(graph, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()
    require(sha256(raw).hexdigest() == digest, 'Dependency graph differs from the release')
    return graph


def replay(files, sources, modules):
    sys.path.insert(0, str(HERE / 'audit'))
    import lean_guard as guard
    guard.LEAN_MB = guard.RSS_MB = 7500
    compiler = find_lean()
    with TemporaryDirectory(prefix='drk-source-') as directory:
        stage = Path(directory).resolve()
        saved = Path.cwd()
        os.environ['LEAN_PATH'] = str(stage)
        for key in ('LEAN_SRC_PATH', 'LEAN_SYSROOT'):
            os.environ.pop(key, None)
        print('One worker, 7,500 MiB limit. Waiting for the shared lock.', flush=True)
        fd = guard.exclusive(guard.LOCK)
        try:
            os.chdir(stage)
            for pos, name in enumerate(modules, 1):
                print(f'[{pos}/{len(modules)}] {name}', flush=True)
                (stage / (name + '.lean')).write_bytes(files[sources[name]].encode())
                args = ['-DElab.async=false', '-DwarningAsError=true', '-DmaxErrors=30',
                        '-DmaxHeartbeats=12000000', '-DmaxRecDepth=18000',
                        '-R', '.', '-o', name + '.olean', name + '.lean']
                require(guard.supervise(guard.command(compiler, args), fd) == 0,
                        'Lean failed in ' + name)
                if name == 'GeneralReplay':
                    graph = inventory(stage, 'general', sources)
                if name == 'Replay':
                    complete = inventory(stage, 'full', sources)
                    require(all(complete[n] == v for n, v in graph.items()),
                            'General dependencies changed in the full replay')
                    graph = complete
        except guard.Stopped as exc:
            raise ValueError(str(exc)) from exc
        finally:
            os.close(fd)
            os.chdir(saved)
    print('Fresh replay and complete dependency comparison passed.')
    return graph


def show(files, sources, names):
    # Resolve public source declarations by the spelling used in their file.
    for name in names:
        found = []
        for path in sorted(sources.values()):
            if path.startswith(('tactics/', 'audit/')):
                continue
            lines = files[path].splitlines()
            scopes = []
            for i, line in enumerate(lines):
                if line.startswith('namespace '):
                    scopes.append(line.split()[1])
                elif re.match(r'^(noncomputable )?section\b', line):
                    scopes.append('')
                elif re.match(r'^end\b', line) and scopes:
                    scopes.pop()
                obj = re.match(r'^(?:@\[[^\]]+\] )?(?:(?:private|noncomputable) )?(?:abbrev|structure|class|def|theorem|instance) ([^ :({\[]+)', line)
                if not obj:
                    continue
                qualified = '.'.join(s for s in scopes + [obj[1]] if s)
                if qualified == name or qualified.endswith('.' + name):
                    end = i + 1
                    while end < len(lines) and (lines[end].startswith(' ') or not lines[end].strip()):
                        end += 1
                    found.append(f'{path}:{i+1}\n' + '\n'.join(lines[i:end]).rstrip())
        require(found, 'No source declaration named ' + name + '. Use its spelling in the file.')
        print('\n\n'.join(found))


def explain(graph, names):
    def resolve(key):
        matches = [n for n in graph if n == key or n.endswith('.' + key)]
        require(len(matches) == 1, 'Expected one name matching ' + key)
        return matches[0]
    start, end = map(resolve, names)
    todo, prev = deque([start]), {start: None}
    while todo:
        name = todo.popleft()
        if name == end:
            steps = []
            while name is not None:
                steps.append(f'{name.split(".")[-1]}  ({graph[name][1]})')
                name = prev[name]
            print('One path through statements and proof terms\n  ' + '\n  '.join(reversed(steps)))
            return
        for dep in graph[name][2]:
            if dep not in prev:
                prev[dep] = name
                todo.append(dep)
    raise ValueError('No dependency path found')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument('--review', action='store_true', help='check files and imports without running Lean')
    choices.add_argument('--show', nargs='+', metavar='NAME', help='print original source blocks')
    choices.add_argument('--replay', action='store_true', help='rebuild and replay from source')
    parser.add_argument('--general', action='store_true', help='replay only the general argument')
    parser.add_argument('--why', nargs=2, metavar=('FROM', 'TO'), help='find a dependency path in a fresh replay')
    args = parser.parse_args()
    if (args.review or args.show) and (args.general or args.why):
        parser.error('--general and --why require a replay')
    files, sources = distribution()
    first, all_modules = plan(files, sources)
    if args.show:
        show(files, sources, args.show)
    elif args.replay or args.general or args.why:
        graph = replay(files, sources, first if args.general else all_modules)
        if args.why:
            explain(graph, args.why)
    else:
        print('File hashes and local imports verified. No proofs were run.')
        for group in ['proof', 'existence', 'tactics', 'audit']:
            print(f'{group:12} {sum(p.startswith(group + "/") for p in sources.values()):3} Lean sources')
        print('Use --replay for the complete kernel check or --general for the general results.')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, KeyError) as exc:
        sys.exit('Check failed. ' + str(exc))

