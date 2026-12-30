"""Inventory one committed compact-dual replay. Reads Git objects, never starts Lean.
Run python3 -B architecture/audit.py [--write] inside this package.
"""
import csv
import gzip
import hashlib
import io
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

REV = 'b67a28a699def7b90fc5af28f4a0b5c19d781e89'
HERE = Path(__file__).resolve().parent
PACKAGE = 'verification/work-intrinsic-return-row-search/'
OLD = 'verification/work-intrinsic-return-row-orbit/'
PROJECT = 'concise-ch2-cp2/'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
INPUT = 'Concise.ContactInput.'
STREAM = '5b0c4d61ed49543913ec86ef446d1d56fd3ff77123b36838d554a241190e22b0'


def require(ok, note):
    if not ok:
        raise ValueError(note)


def git(*args):
    return subprocess.check_output(['git', '-C', str(HERE), *args])


def read(name):
    return git('show', REV + ':' + PROJECT + name)


def table(name):
    return csv.DictReader(io.StringIO(read(PACKAGE + name).decode()), delimiter='\t')


def graph():
    """The archive and replay delta contain direct edges, including proof terms."""
    receipt = json.loads(read(PACKAGE + 'signed/standalone/fold-receipt.json'))
    require(receipt['input']['source'] == STREAM, 'different stream')
    total, _, recorded, readback, reached, proofs, delta, classified = receipt['result']
    raw = read(OLD + 'audit.json.gz')
    pins = read(OLD + 'SHA256SUMS')
    require(hashlib.sha256(pins).hexdigest() == '7accbc4ca9798c817430581ba783bb2310b153a5c5348efef7985a97eca70b81', 'archive')
    require(hashlib.sha256(raw).hexdigest() + '  audit.json.gz' in pins.decode().splitlines(), 'archive ledger')
    arc = json.loads(gzip.decompress(raw))
    deps, kinds, modules = {}, {}, {}

    def add(n, k, m, ds):
        require(n not in deps, 'duplicate ' + n)
        deps[n] = set(ds)
        kinds[n] = k
        modules[n] = m

    for n, m, k, _, ds in arc['entries']:
        add(n, k, m, ds)
    old = set(deps)
    for n, k, ds in delta:
        add(n, k, '<implicit>', ds)
    require(len(deps) == total == 17000 and len(old) == 14313, 'union')
    require(all(ds <= deps.keys() for ds in deps.values()), 'unresolved dependency')
    thms = {n for n in deps if kinds[n] == 'theorem'}
    require(len(thms) == recorded == readback == 13312, 'recordings')
    audit_names = {n for n, k, a in classified}
    sites = {}
    # Earlier inventories map renamed probe declarations, extensions and the
    # portable prelude. Do not count duplicate prelude entries or generated names.
    for src, key in [('signed/inventory.tsv', 'name'), ('paths/search-coverage.tsv', 'replay_name'),
                     ('paths/extensions.tsv', 'name'), ('paths/reflection.tsv', 'name'),
                     ('signed/standalone/inventory.tsv', 'declaration')]:
        for row in table(src):
            n = row[key]
            m = row.get('module', row.get('source_module'))
            if m == 'generated' or n not in audit_names:
                continue
            require(n in deps, 'unknown site ' + n)
            if n in sites:
                require(src == 'signed/standalone/inventory.tsv' and sites[n][0] == m, n)
                continue
            sites[n] = (m, row.get('line', row.get('standalone_line')))
            if n not in old:
                modules[n] = m
    roots = set(sites)
    require(len(roots) == 2208 and len(roots & thms) == 1936, 'selected names')
    require({n for n, k, a in classified} == roots | (thms - old), 'classification')
    selected = close(deps, roots)
    require(len(selected) == reached and len(selected & thms) == proofs, 'selected closure')
    require(set(deps) - selected <= old, 'unreached addition')
    return deps, kinds, modules, sites, old, thms, selected


def close(deps, names):
    seen = set()
    todo = list(names)
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(deps[n] - seen)
    return seen


# These are explicit choices of public conclusions, not a minimality claim.
MAIN = ('hs_exact_criterion', 'hs_exact_joint_selection', 'hs_exact_scale_relation', 'hs_exact_restart')
ENDPOINTS = {
    'selection': MAIN,
    'arithmetic': ('hs_exact_arithmetic',),
    'measurements': ('hs_exact_geometry',),
    'existence': ('hs_exact_geometry_entry',),
    'record': ('hs_admitted_record',),
    'iteration': ('hs_admitted_cycle',),
    'productive_model': ('hs_admitted_model',),
    'truth': ('hs_exact_truth',),
    'search': ('sr_fold_complete', 'sr_fold_unit_rule', 'sr_fold_unit_model'),
}
DETAIL = ('hs_exact_criterion', 'hs_exact_joint_selection', 'hs_exact_scale_relation',
          'hs_exact_restart', 'hs_exact_readback', 'hs_admitted_datum', 'hs_admitted_rows',
          'hs_report', 'hs_exact_common_model', 'sgl_exists', 'hs_exact_point_test',
          'hs_exact_line_test', 'hs_one_datum', 'hs_admitted_rejected')


def proof_reports():
    deps, kinds, modules, sites, old, thms, selected = graph()
    names = set(deps)
    roots = set(sites)
    parts = {label: close(deps, [NS + n for n in ns]) for label, ns in ENDPOINTS.items()}
    main = parts['selection']
    ar, geo = parts['arithmetic'], parts['measurements']
    require(all(s <= selected for s in parts.values()), 'unselected endpoint')
    require({NS + n for n in ['am_mul','am_inverse','am_star','hs_exact_equations',
                              'hs_exact_units','hs_exact_repeat']} <= main, 'selection ingredients')
    require(not ((ar & geo) - main), 'shared layer insufficient')
    require(not any(modules[n] == 'SignedExactBits' for n in geo), 'geometry uses bit layer')
    require(not {NS+'hs_exact_geometry_entry', NS+'sgl_exists'} & main, 'selection uses model')
    require(not (parts['record'] | parts['iteration']) & {NS+'sgl_exists'}, 'criterion uses witness')
    bits = {n for n, (m, _) in sites.items() if m == 'SignedExactBits'}
    geometry = {n for n, (m, _) in sites.items() if m == 'SignedExactGeometry'}
    common = {n for n, (m, _) in sites.items() if m == 'SignedExactCommon'}
    require(not close(deps, geometry) & bits, 'geometry file uses bit results')
    require(len(set().union(*(deps[n] for n in common)) & bits) == 5, 'common imports')
    counts = [('result','declarations','theorems','named_roots_used','outside_selection',
               'outside_selection_theorems','selection_not_used','entry_names')]
    groups = defaultdict(set)
    for name, module in modules.items():
        groups[module].add(name)
    uses = defaultdict(set)
    for name, direct in deps.items():
        for d in direct:
            uses[d].add(name)

    def measure(label, s, title='-'):
        counts.append((label, len(s), len(s & thms), len(s & roots), len(s - main),
                       len((s - main) & thms), len(main - s), title))

    measure('datum', close(deps, [INPUT+'datum']), INPUT+'datum')
    for label, s in parts.items():
        measure(label, s, ' '.join(ENDPOINTS[label]))
    for short in DETAIL:
        measure(short, close(deps, [NS + short]), short)
    measure('arithmetic_and_measurements_intersection', ar & geo)
    measure('selection_with_existence', main | parts['existence'])
    measure('selection_with_extensions', main | ar | geo)
    measure('selection_with_extensions_and_existence', main | ar | geo | parts['existence'])
    measure('record_and_iteration', parts['record'] | parts['iteration'])
    measure('selection_record_iteration', main | parts['record'] | parts['iteration'])
    measure('selection_existence_record_iteration', main | parts['existence'] | parts['record'] | parts['iteration'])
    measure('selection_both_extensions_and_full_return',
            main | ar | geo | parts['existence'] | parts['record'] | parts['iteration'] | parts['productive_model'])
    measure('public_results', set().union(*parts.values()))
    measure('selected', selected)
    measure('retained_archive_only', names - selected)
    measure('replay', names)
    module_rows = [('module', 'declarations', 'theorems', 'selected', 'roots', *parts, 'archive_only')]
    for m, s in sorted(groups.items()):
        module_rows.append((m, len(s), len(s & thms), len(s & selected), len(s & roots),
                            *(len(s & p) for p in parts.values()), len(s - selected)))
    site_rows = [('module','line','kind','name','direct_users','in_archive',*parts)]
    for n, (m, line) in sorted(sites.items(), key=lambda pair: (pair[1][0], int(pair[1][1]))):
        site_rows.append((m, line, kinds[n], n, len(uses[n] - {n}), int(n in old),
                          *(int(n in p) for p in parts.values())))
    return {'results': counts, 'modules': module_rows, 'roots': site_rows}


def file_tree():
    files = {}
    for line in git('ls-tree', '-rl', '-z', '--full-tree', REV + ':' + PROJECT.rstrip('/')).split(b'\0'):
        if line:
            data, name = line.split(b'\t', 1)
            mode, kind, oid, size = data.split()
            if kind == b'blob' and mode in (b'100644', b'100755'):
                files[name.decode()] = (oid.decode(), int(size))
    return files


def lines_by_blob(blobs, package_lean):
    """Count physical lines once per distinct object without checking out the tree."""
    counts, bodies = {}, {}
    with subprocess.Popen(['git','-C',str(HERE),'cat-file','--batch'],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        for oid, size in sorted(blobs):
            child.stdin.write((oid+'\n').encode())
            child.stdin.flush()
            head = child.stdout.readline().decode().split()
            require(head == [oid,'blob',str(size)], 'blob header '+oid)
            data = child.stdout.read(size)
            require(len(data) == size and child.stdout.read(1) == b'\n', 'short blob')
            if oid in package_lean:
                bodies[oid] = data.decode()
            counts[oid] = data.count(b'\n') + int(bool(data) and not data.endswith(b'\n'))
        child.stdin.close()
        require(child.wait() == 0, 'git cat-file')
    return counts, bodies


def local_modules(lean, lens, bodies, sites):
    """Link inventoried declarations to files. Local imports are not proof edges."""
    files = {Path(p).stem:p for p in lean}
    require(len(files) == len(lean), 'ambiguous local module')
    imports = {}
    for m, p in files.items():
        imports[m] = set(re.findall(r'(?m)^import ([\w.]+)', bodies[lean[p][0]])) & files.keys()
    names = defaultdict(list)
    for row in sites[1:]:
        if not row[5] and row[0] in files:
            names[row[0]].append(row)
    status = {'prior': 'pinned copy', 'legacy':'historical demo',
              'signed/standalone':'assembled comparison'}
    out = [('file','lines','role','local_import_closure_incl_self','named','outside_profiles',*ENDPOINTS)]
    for m, p in sorted(files.items(), key=lambda item:item[1]):
        rows = names[m]
        role = status.get(str(Path(p).parent), 'module')
        if m == 'Comparison':
            role = 'partial via ComparisonCore'
        require(bool(rows) == (role == 'module'), 'unmapped local module '+m)
        out.append((p,lens[lean[p][0]],role,len(close(imports,[m])),len(rows),
                    sum(not any(r[6:]) for r in rows),
                    *(sum(r[j] for r in rows) for j in range(6,len(sites[0])))))
    require('SignedFace' in close(imports,['SignedExactSelection']), 'earlier proof not imported')
    require('SignedExactBits' in imports['SignedExactGeometry'], 'geometry import')
    require('SignedExactBits' not in imports['SignedExactCommon'], 'common import')
    return out


def physical_reports(sites):
    files = file_tree()
    local = {name[len(PACKAGE):]: obj for name, obj in files.items() if name.startswith(PACKAGE)}
    source = {name: obj for name, obj in files.items() if name.endswith('.lean')}
    lean = {name: obj for name, obj in local.items() if name.endswith('.lean')}
    scripts = {name: obj for name, obj in local.items() if name.endswith(('.py','.sh'))}
    fragments = {name: obj for name, obj in local.items() if name.endswith('.inc')}
    lens, bodies = lines_by_blob(set(source.values()) | set(scripts.values()) | set(fragments.values()),
                                 {oid for oid,size in lean.values()})
    stats = [('scope','files','distinct_blobs','lines','distinct_blob_lines','bytes','distinct_blob_bytes')]

    def report(scope, items):
        objs = list(items.values())
        unique = set(objs)
        stats.append((scope,len(objs),len(unique),sum(lens[h] for h,_ in objs),
                      sum(lens[h] for h,_ in unique),sum(b for _,b in objs),sum(b for _,b in unique)))

    report('all_concise_lean', source)
    report('package_lean', lean)
    report('package_scripts', scripts)
    report('package_fragments', fragments)
    ingested = {}
    for folder in ('signed', 'signed/next', 'fold', 'core', 'logic', '.', 'prior', 'legacy', 'signed/standalone'):
        s = {p:v for p,v in lean.items() if str(Path(p).parent) == folder}
        require(s and not (ingested.keys() & s.keys()), folder)
        ingested.update(s)
        report(folder, s)
    require(ingested == lean, 'unclassified Lean paths')
    duplicates = [('file','bytes','same_content_elsewhere','example_path_in_concise')]
    external = defaultdict(list)
    for file, obj in files.items():
        if not file.startswith(PACKAGE):
            external[obj].append(file)
    for file, obj in sorted(local.items()):
        others = sorted(external[obj], key=lambda s: (not s.startswith(OLD),len(s),s))
        if others:
            duplicates.append((file, obj[1], len(others), others[0]))
    require(all(any(s.startswith(OLD) for s in external[o]) for f,o in local.items()
                if f.startswith('prior/')), 'pinned predecessor copy')
    by_content = defaultdict(list)
    for name, obj in local.items():
        by_content[obj].append(name)
    require([sorted(g) for g in by_content.values() if len(g)>1] ==
            [['forbidden.txt','legacy/forbidden.txt']], 'package duplicates')
    return {'sizes':stats, 'copies':duplicates, 'local-modules':local_modules(lean, lens, bodies, sites)}


def main():
    require(sys.argv[1:] in ([], ['--write']), 'expected --write or no arguments')
    proofs = proof_reports()
    for key, rows in {**proofs, **physical_reports(proofs['roots'])}.items():
        out = io.StringIO()
        csv.writer(out, delimiter='\t', lineterminator='\n').writerows(rows)
        path = HERE / (key + '.tsv')
        if '--write' in sys.argv:
            path.write_text(out.getvalue())
        require(path.read_text() == out.getvalue(), 'stale '+path.name)
        print(path.name, len(rows)-1, 'rows checked')


if __name__ == '__main__':
    main()
