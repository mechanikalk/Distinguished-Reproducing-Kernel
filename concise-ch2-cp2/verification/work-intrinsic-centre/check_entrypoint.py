"""Verify the direct, geometric, concrete and complete replays, plus their exact inputs."""
import argparse
import re
import shutil
import subprocess
import sys
from pathlib import Path
from build import ROOT, MODEL, SYS, LEAN, EXTERNAL, PINS, load, save, sha, require, manifest, build

CP = ROOT/'checkpoint.json'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
ROOTS = {'direct': 'direct_selection', 'geometry': 'selection_by_geometry',
         'witness': 'centre_witness'}
REQUIRED = {'centre_roots_iff', 'central_pair', 'roots_observation', 'central_iff_parallel',
            'compact_cells', 'partner_cells', 'spread_rank', 'signed_rank', 'whole_phase_iff',
            'geometric_realization', 'independent_heights', 'independent_tests',
            'model_roots_iff', 'comparison_insufficient', 'roots_fold', 'joint_phase_iff'}
DEFS = {'CentralMotion','SquaresTo','CentreRoots','FourReadings'}


def predecessor():
    subprocess.run([sys.executable, '-B', 'check_entrypoint.py'], cwd=MODEL, check=True)
    data = load(MODEL/'checkpoint.json')
    known = dict(data['imports'])
    archive = MODEL / 'builds' / data['archive']
    result = load(archive/'result.json')
    for file, digest in result['files'].items():
        if file.endswith('.olean'):
            known[str(MODEL/file)] = digest
    return known


def check_imports(report, order, known):
    dirs = [Path(p) for p in (ROOT/'lean_path.txt').read_text().strip().split(':')]
    index = {}
    for d in dirs:
        for f in d.glob('*.olean'):
            index.setdefault(f.stem, f)
    actual = {}
    for m in report['actual_imports']:
        if m in order:
            continue
        if '.' in m:
            rel = m.replace('.', '/') + '.olean'
            f = next((d/rel for d in dirs if (d/rel).is_file()), None)
        else:
            f = index.get(m)
        require(f is not None and str(f) in known, 'untracked import '+m)
        actual[str(f)] = known[str(f)]
    return actual


def validate(report, order):
    mods = sorted(order[:-1])
    require(report['status']=='passed' and report['owned_modules']==mods, 'ownership')
    imports = set(report['actual_imports'])
    blocked = set((ROOT/'forbidden.txt').read_text().splitlines())
    require(report['forbidden_modules']==sorted(blocked), 'exclusion list')
    require(set(mods) <= imports and not any(m.startswith(('Mathlib','Drk')) for m in imports),
            'missing module or unexpected library')
    rows = report['rows']
    names = {r['name'] for r in rows}
    proofs = {r['name']:r['type'] for r in rows if r['kind']=='theorem'}
    definitions = {r['name'] for r in rows if r['kind']=='definition'}
    require(definitions == {NS+n for n in DEFS}, 'definition inventory')
    require({NS+n for n in REQUIRED} <= set(proofs), 'critical results')
    require(len(proofs)==report['theorem_count'] and len(names)==len(rows)==report['owned_count']
            ==report['declaration_count']==len(proofs)+len(definitions), 'declaration count')
    require(report['excluded_count']==0 and not report['excluded'], 'excluded mathematics')
    require({r['module'] for r in rows}==set(mods) and
            all(not r['axioms'] and r['type'] and r['is_theorem']==(r['kind']=='theorem')
                for r in rows), 'missing module, empty type or dependency on axioms')
    metrics = dict(theorems=len(proofs), definitions=len(definitions), modules=len(mods),
                   excluded_modules=len(blocked), excluded_on_import_path=len(imports & blocked))
    for label in [*ROOTS, 'all_theorems']:
        r = report[label]
        expected = proofs if label=='all_theorems' else {NS+ROOTS[label]:proofs[NS+ROOTS[label]]}
        require(r['root_types']==expected and set(r['roots'])==set(expected), 'roots '+label)
        sub = set(r['submitted'])
        deps = set(r['dependency_theorems'])
        owners = set(r['dependency_modules'])
        gen = set(r['generated_recursors'])
        require(owners <= imports and not owners & blocked, 'dependency modules '+label)
        require(not sub & gen and len(sub|gen)==r['checked_size'] and
                r['initial_size']==r['import_count']==r['trust_level']==0, 'kernel setup')
        require(set(expected) <= deps <= sub, 'missing theorem')
        require(not sub.intersection({'sorryAx','propext','Classical.choice','Quot.sound'}),
                'nonconstructive dependency')
        if label in ('direct','geometry'):
            require(not any(n.startswith(('Nat.','Int.','List.','Concise.FieldModel.',
                                          'Concise.ClaudeModel.')) for n in sub), 'model in '+label)
            require('CentreEntry' not in owners, 'entry dependency '+label)
        if label == 'all_theorems':
            require(names <= sub and sub==set(report['owned_dependencies']), 'partial replay')
            require(r['verified_memberships']==r['dependency_theorems'], 'incomplete membership')
        metrics[label] = dict(terms=len(sub), proofs=len(deps), modules=len(owners),
                              memberships=len(r['verified_memberships']), generated=len(gen))
        print(f"{label}  {len(sub)} declarations, {len(deps)} proofs, "
              f"{len(r['verified_memberships'])} memberships, no family-search dependency")
    return metrics

def validate_build(fresh, order, graph):
    require(fresh.resolve().parent==(ROOT/'builds').resolve(), fresh)
    data = load(fresh/'result.json')
    require(data['compiler']==sha(LEAN) and data['LEAN_SYSROOT']==str(SYS), 'compiler')
    require(data['LEAN_PATH']==str(fresh)+':'+(ROOT/'lean_path.txt').read_text().strip(), 'search path')
    require(len(data['commands'])==len(order), 'command count')
    for m,c in zip(order,data['commands']):
        cmd = [str(LEAN),'-DwarningAsError=true','-R',str(fresh),m+'.lean','-o',m+'.olean']
        require(c['code']==0 and c['command']==cmd, 'compiler invocation '+m)
        source = (fresh/(m+'.lean')).read_text()
        expect = {fresh/(d+'.olean') for d in graph[m]} | {EXTERNAL['Init']}
        for d in EXTERNAL:
            if re.search('^import '+d+'$', source, re.M):
                expect.add(EXTERNAL[d])
        require(set(map(Path,c['resolved']))==expect, 'resolved imports '+m)
    for file,digest in data['files'].items():
        require(sha(fresh/file)==digest, 'edited build file '+file)
    for f in [m+'.lean' for m in order]+['build.py','modules.txt','forbidden.txt','lean_path.txt']:
        require(data['files'][f]==sha(ROOT/f), 'stale source '+f)
    return load(fresh/'centre-audit.json')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument('--seal',metavar='ARCHIVE', help='seal one of the two recorded clean builds')
    modes.add_argument('--rebuild',action='store_true')
    args = ap.parse_args()
    order,graph = manifest()
    if args.seal:
        require(not CP.exists(),'already sealed')
        archive = args.seal
    else:
        cp = load(CP)
        archive = cp['archive']
        for f,d in cp['local_files'].items():
            require(sha(ROOT/f)==d, 'changed '+f)
    known = predecessor()
    progress = load(ROOT/'foundation-progress.json')
    require(archive in progress['receipts'] and len(progress['receipts'])>=2, 'missing repeat')
    primary = ROOT/'builds'/archive
    report = validate_build(primary,order,graph)
    metrics = validate(report,order)
    require(metrics==progress['metrics'], 'incorrect report metrics')
    for name,digest in progress['receipts'].items():
        other = ROOT/'builds'/name
        require(sha(other/'result.json')==digest, 'build record '+name)
        require(sha(other/'centre-audit.json')==progress['report_sha256'], 'report digest '+name)
        if name!=archive:
            require(validate_build(other,order,graph)==report, 'non-reproducible audit')
    imports = check_imports(report,order,known)
    outputs = [m+ext for m in order for ext in ('.olean','.log')]+['centre-audit.json']
    inventory = [r for r in report['rows'] if r['is_theorem']]
    if args.seal:
        for f in outputs:
            shutil.copyfile(primary/f, ROOT/f)
        save(ROOT/'theorems.json',inventory)
    require(load(ROOT/'theorems.json')==inventory, 'inventory')
    for f in outputs:
        require(sha(ROOT/f)==sha(primary/f), 'local output '+f)
    local = ['README.md','foundation-progress.json','modules.txt','forbidden.txt','lean_path.txt',
             'lean.sh','build.py','check_entrypoint.py','centre-audit.json','theorems.json']
    local += [m+'.lean' for m in order]
    current = dict(status='passed',archive=archive,metrics=metrics,imports=imports,
                   pins={str(p):d for p,d in PINS.items()},local_files={f:sha(ROOT/f) for f in local})
    if args.seal:
        save(CP,current)
    else:
        require(cp==current, 'different checkpoint')
    if args.rebuild:
        fresh = build()
        other = validate_build(fresh,order,graph)
        require(other==report and check_imports(other,order,predecessor())==imports,
                'different results on clean build')
    print(f"Verified {len(inventory)} local proofs and {len(imports)} inherited compiler inputs")


if __name__=='__main__':
    main()
