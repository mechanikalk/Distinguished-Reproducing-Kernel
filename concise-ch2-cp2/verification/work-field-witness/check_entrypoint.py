"""Validate the closed field and phase proofs, saved inventory, and predecessor evidence."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from build import ROOT, HEIGHT, SYS, LEAN, PINS, Path, load, save, require, sha, manifest, build, shutil

CP = ROOT/'checkpoint.json'
NS = 'Concise.FieldModel.'
LEGACY = ['Concise.NativeIncidence.history', 'Concise.NativeIncidence.unique_solution',
          'Concise.NativeIncidence.consequences', 'Concise.NativeFourFamilySearch.only_complex']
MANDATORY = {'field_exists', 'countable_witnesses', 'both_starts', 'two_fields', 'source_exists',
             'unconditional', 'incidence_witness', 'verify_proof', 'table_verifies',
             'no_incidence_bridge', 'no_links_bridge', 'phase_coordinate', 'phase_test_iff',
             'ground_fails_phase', 'extension_passes_phase', 'selected_phase', 'selected_source',
             'distinct_returns', 'orientation_reading', 'coordinates'}

def prior():
    cp = load(HEIGHT/'checkpoint.json')
    paths = dict(cp['evidence'])
    for m in cp['modules']:
        for k in ('source', 'artifact', 'build_result'):
            require(paths.get(m[k],m[k+'_sha256']) == m[k+'_sha256'], m[k])
            paths[m[k]] = m[k+'_sha256']
    def checked(k):
        require(sha(k) == paths[k], f'changed predecessor {k}')
    with ThreadPoolExecutor(max_workers=5) as pool:
        list(pool.map(checked,paths))
    entry = next(m for m in cp['modules'] if m['module']=='NativeIncidenceHeightEntry')
    p = load(entry['build_result'])['LEAN_PATH'].split(':')
    expected = ':'.join(str((ROOT.parents[1]/x).resolve()) for x in p)
    require((ROOT/'lean_path.txt').read_text().strip()==expected, 'changed ancestor path')
    print(f'Checked {len(paths)} predecessor files',flush=True)
    return paths

def reviews(order):
    seen = set()
    for group in ('base','tower','result'):
        report = load(ROOT/'reviews'/(group+'-review.json'))
        require(report['verdict']=='pass' and not report.get('unresolved'), group)
        for f,d in report['reviewed_files'].items():
            require(f not in seen and sha(ROOT/f)==d, 'stale review '+f)
            seen.add(f)
    require(seen=={m+'.lean' for m in order}, 'incomplete source review')

def imports_for(report,paths,order):
    dirs = [Path(p) for p in (ROOT/'lean_path.txt').read_text().strip().split(':')]
    files = {}
    index = {}
    for d in dirs:
        for f in d.glob('*.olean'):
            index.setdefault(f.stem, f)
    for name in report['actual_imports']:
        if name in order:
            continue
        if '.' in name:
            rel = name.replace('.','/')+'.olean'
            f = next((d/rel for d in dirs if (d/rel).is_file()),None)
        else:
            f = index.get(name)
        require(f is not None, name)
        if SYS not in f.parents:
            require(str(f) in paths, 'unreviewed ancestor '+str(f))
        files[str(f)] = paths.get(str(f)) or sha(f)
    return files

def validate(report,order):
    require(report['status']=='passed' and report['owned_modules']==sorted(order[:-1]), 'ownership')
    imports = set(report['actual_imports'])
    require({'NativeIncidenceSolution','NativeFourFamilySearch','NativeAxialSelectionBootstrap',
             'NativeIncidenceHeightSelection'} <= imports, 'missing earlier selection')
    require(not any(m.startswith(('Mathlib','Drk')) for m in imports), 'non-native import')
    rows,excluded = report['rows'],report['excluded']
    names = {r['name'] for r in rows}
    skipped = {r['name'] for r in excluded}
    proofs = {r['name']:r['type'] for r in rows if r['is_theorem']}
    require(len(names)==len(rows)==report['owned_count'] and
            len(skipped)==len(excluded)==report['excluded_count'] and
            len(names|skipped)==report['declaration_count'] and
            len(proofs)==report['theorem_count'], 'counts')
    require({r['module'] for r in rows}==set(order[:-1]),'missing module')
    require(all(r['is_theorem']==(r['kind']=='theorem') and r['type'] and
                not r['axioms'] for r in rows), 'axiom in mathematics')
    require(all(r['reason'] in {'ring tactic','notation','compiler recursion'} for r in excluded),
            'unexpected exclusion')
    require({NS+n for n in MANDATORY} <= set(proofs), 'missing critical proof')
    require(sum(r['module'].startswith('Claude') and r['is_theorem'] for r in rows)==126,'model count')
    require(not skipped.intersection(report['owned_dependencies']), 'excluded dependency')
    for family in ('unconditional','selected_source','all_theorems'):
        a = report[family]
        expected = proofs if family=='all_theorems' else {NS+family:proofs[NS+family]}
        require(a['root_types']==expected and set(a['roots'])==set(expected), family)
        sub = set(a['submitted'])
        generated = set(a['generated_recursors'])
        require(not sub.intersection(generated) and len(sub|generated)==a['checked_size'] and
                a['initial_size']==a['import_count']==a['trust_level']==0, 'nonempty start')
        require(set(expected) <= set(a['dependency_theorems']) <= sub, 'missing dependency')
        require(not sub.intersection(LEGACY+['propext','Classical.choice','Quot.sound','sorryAx']),
                'nonconstructive dependency')
        if family=='all_theorems':
            require(names <= sub and sub==set(report['owned_dependencies']), 'partial math replay')
            require(a['verified_memberships']==a['dependency_theorems'], 'missing recording')
        if family=='selected_source':
            require(any(n.endswith('.phase_bootstrap') for n in sub), 'phase bootstrap unused')
        print(f"{family}  {len(expected)} theorem roots, {len(sub)} declarations, "
              f"{len(generated)} extra recursors, {len(a['verified_memberships'])} recorded")
    return dict(theorems=len(proofs), mathematical_declarations=len(rows), owned_modules=len(order)-1,
                excluded=dict(Counter(x['reason'] for x in excluded)),
                memberships=len(report['all_theorems']['verified_memberships']))

def validate_build(fresh,order):
    data=load(fresh/'result.json')
    require(data['compiler']==sha(LEAN) and data['LEAN_SYSROOT']==str(SYS),'wrong compiler')
    require(data['LEAN_PATH']==str(fresh)+':'+(ROOT/'lean_path.txt').read_text().strip(), 'search path')
    require(len(data['commands'])==len(order),'command count')
    for m,c in zip(order,data['commands']):
        cmd=[str(LEAN),'-DwarningAsError=true','-R',str(fresh),m+'.lean','-o',m+'.olean']
        require(c['code']==0 and c['command']==cmd, 'failed compiler call '+m)
    for k,v in data['files'].items():
        require(sha(fresh/k)==v, 'edited build file '+k)
    for f in [m+'.lean' for m in order]+['build.py','lean_path.txt','modules.txt']:
        require(data['files'][f]==sha(ROOT/f), 'source changed '+f)
    require(sha(ROOT/'checks/Selection.lean')==data['files']['Selection.lean'], 'stale probe')
    log=(fresh/'Selection.log').read_text().splitlines()
    require(len(log)==9 and all(line=="'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for n,line in zip(LEGACY,log)) and all('does not depend on any axioms' in line
            for line in log[4:]),'old selection axiom comparison')
    return load(fresh/'field-audit.json')

def materialize(fresh, report, order):
    # Only refresh the local development artifacts, never those on the inherited path.
    for m in order:
        for ext in ('.olean','.log'):
            shutil.copyfile(fresh/(m+ext), ROOT/(m+ext))
    shutil.copyfile(fresh/'Selection.log',ROOT/'checks/Selection.log')
    shutil.copyfile(fresh/'field-audit.json',ROOT/'field-audit.json')
    save(ROOT/'theorems.json',[r for r in report['rows'] if r['is_theorem']])

def verify(archive, order, install=False):
    fresh = ROOT/'builds'/archive
    require(fresh.resolve().parent == (ROOT/'builds').resolve(), archive)
    report = validate_build(fresh,order)
    metrics = validate(report,order)
    if install:
        materialize(fresh,report,order)
    require(load(ROOT/'field-audit.json')==report, 'saved report differs')
    require(load(ROOT/'theorems.json')==[r for r in report['rows'] if r['is_theorem']], 'theorem list')
    for m in order:
        for ext in ('.olean','.log'):
            require(sha(fresh/(m+ext))==sha(ROOT/(m+ext)), 'local output '+m)
    require(sha(ROOT/'checks/Selection.log')==sha(fresh/'Selection.log'),'probe output')
    return report,metrics

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    modes=ap.add_mutually_exclusive_group()
    modes.add_argument('--seal',metavar='ARCHIVE',help='initial clean build directory name')
    modes.add_argument('--rebuild',action='store_true')
    args=ap.parse_args()
    order,_=manifest()
    reviews(order)
    if args.seal:
        require(not CP.exists(), 'checkpoint already sealed')
        archive=args.seal
    else:
        snapshot=load(CP)
        archive=snapshot['archive']
        for f,d in snapshot['local_files'].items():
            require(sha(ROOT/f)==d, 'changed '+f)
    paths=prior()
    report,metrics=verify(archive,order,bool(args.seal))
    progress=load(ROOT/'foundation-progress.json')
    require(progress['report_sha256']==sha(ROOT/'field-audit.json'), 'unexpected report digest')
    require(archive in progress['receipts'] and len(progress['receipts'])>=2, 'missing repeat build')
    for name,d in progress['receipts'].items():
        other=ROOT/'builds'/name
        require(sha(other/'result.json')==d, 'changed build receipt')
        if name!=archive:
            require(validate_build(other,order)==report and
                    sha(other/'field-audit.json')==progress['report_sha256'], 'repeat mismatch')
    imports=imports_for(report,paths,order)
    if args.seal:
        local=[ROOT/'builds'/archive/'result.json',ROOT/'README.md',ROOT/'foundation-progress.json',
               ROOT/'modules.txt',ROOT/'lean_path.txt',ROOT/'lean.sh',ROOT/'check_entrypoint.py',
               ROOT/'field-audit.json',ROOT/'theorems.json',ROOT/'build.py',ROOT/'checks/Selection.lean',
               ROOT/'checks/Selection.log',*ROOT.glob('*.lean'),*ROOT.glob('reviews/*-review.json')]
        save(CP,dict(status='passed',archive=archive,metrics=metrics,predecessor_files=len(paths),
                     pins={str(p):d for p,d in PINS.items()},imports=imports,
                     local_files={str(f.relative_to(ROOT)):sha(f) for f in local}))
    else:
        require(snapshot['metrics']==metrics and snapshot['imports']==imports and
                snapshot['pins']=={str(p):d for p,d in PINS.items()} and
                len(paths)==snapshot['predecessor_files'], 'checkpoint differs')
    if args.rebuild:
        fresh=build()
        other=validate_build(fresh,order)
        require(other==report,'clean replay differs')
        require(imports_for(other,prior(),order)==imports,'an input changed during rebuild')
        print('Rebuild matched the entire inventory and all three kernel replays')
    print('Field and phase checks passed')

if __name__=='__main__':
    main()

