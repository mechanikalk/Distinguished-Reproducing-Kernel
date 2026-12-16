"""Check contact selection and failure of total convergence."""
import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from build import ROOT, MODEL, SYS, LEAN, EXTERNAL, PINS, load, save, sha, require, manifest, build

CP = ROOT/'checkpoint.json'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
FM = 'Concise.FieldModel.'
AX = NS+'RealAxis.'
EXT = NS+'ExtensionTest.'
AF = NS+'ActionFrame.'
DR = NS+'Driven.'
ET = NS+'EdgeTest.'
SV = NS+'Contact.'
PRIOR = NS+'Binary.'
OLD = NS+'Repeat.'
SEED = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.'
SIDES = (SV+'Test',SEED+'Equivalent',NS+'Links',OLD+'Law')
ROOTS = {'direct': SV+'select', 'recovery': SV+'criterion',
         'witness': FM+'Euclid.failed_contact'}

def source_names(rows, modules):
    """Associate every explicit declaration with its exact compiled name and source line."""
    names = {}
    kinds = {'def':'definition','instance':'definition','abbrev':'definition',
             'structure':'inductive','theorem':'theorem'}
    for module in modules:
        scope = ''
        for i, line in enumerate((ROOT/(module+'.lean')).read_text().splitlines(), 1):
            if line.startswith('end '):
                scope = '.'.join(scope.split('.')[:-len(line.split()[1].split('.'))])
            if line.startswith('namespace '):
                name = line.split()[1]
                scope = (scope+'.' if scope else '')+name
            m = re.match(r'^(?:noncomputable )?(def|structure|theorem|instance|abbrev) (\w+)\b',line)
            if not m:
                continue
            key = scope+'.'+m.group(2)
            require(key in rows and rows[key]['module']==module and
                    rows[key]['kind']==kinds[m.group(1)] and key not in names, key)
            names[key] = (module,i,m.group(1))
    return names

def guide(rows, modules, report):
    headings = ['direct','recovery','witness']
    table = ['# Reconstruction from contact incidence','',
        'The columns mark transitive dependencies of the three independently replayed theorems. '
        'The first is conditional selection, the second is the exact criterion, and the third is the example where total convergence fails. '
        'Every row links to the declaration. The complete [kernel inventory](probes/declarations.jsonl) includes generated declarations and inherited proofs.','',
        '| Declaration | Kind | Selection | Criterion | Example |',
        '| --- | --- | --- | --- | --- |']
    graphs = [set(report[k]['submitted']) for k in headings]
    for name,(module,line,kind) in source_names(rows, modules).items():
        short = name.removeprefix(FM).removeprefix(NS)
        flags = ' | '.join('yes' if name in g else '–' for g in graphs)
        table.append(f'| [{short}]({module}.lean#L{line}) | {kind} | {flags} |')
    return '\n'.join(table)+'\n'

def input_guide(rows):
    """Index the independent statement. Keep generated declarations in the full JSON inventory."""
    from probes.query import walk
    closures = [set(walk(rows,n)) for n in SIDES]
    lhs = closures[0]
    rhs = set.union(*closures[1:])
    def count(s):
        return sum(k.startswith('Concise.') for k in s)
    require(not any(name in lhs for name in
        (EXT+'Copies', AX+'FiniteCentres', NS+'RankTest.Readout', AX+'FiniteTest',
         NS+'Probes.Entries',NS+'OrbitSeparated',NS+'Contrast',NS+'AxisCover',NS+'ProbeFrame',
         NS+'RawOrient', NS+'ReturnsAt', NS+'Fibres.Meets', NS+'MotionTest.GermInvariant', ET+'Reports', ET+'Movable', ET+'VisibleMotion',
         NS+'ContactsTest.PairedLive', NS+'TwinRepresentative', NS+'Readings.MovesFrame',
         AF+'Active', AF+'Branches', DR+'Runs', DR+'drive', DR+'Persistent', DR+'Feedback', AF+'Focus', NS+'MotionTest.Trace', NS+'RawSwap', NS+'Coupled', NS+'ContactsTest.Conditions', NS+'WholeComparison', NS+'PointLogic', NS+'OrbitSource',NS+'Common.Moving',NS+'Common.DatumTest',NS+'Common.Reporting',OLD+'ReadRows',OLD+'Describe',OLD+'Law',OLD+'Reports',NS+'Common.Shared',NS+'OrbitEquation',NS+'DualTests',NS+'Commute',NS+'DilationTriple',NS+'Start',NS+'PhaseImage',NS+'Links',DR+'Script',SEED+'Dual',PRIOR+'Complete',PRIOR+'Law',NS+'PlaneTests',NS+'ContactSlide',NS+'AlongPencil',SEED.removesuffix('Seed.')+'Generation.Slide','Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Live')),
        'additional input or conclusion in Law')
    text = ['# Input and recovery on the original points', '',
        'The first column after each name shows the dependencies of the new test. Nonuniversality uses only logic and the input relation. '
        'The next three columns give the predicates on the existence side of the equivalence. '
        'A mark includes indirect references. The final column gives the original module.', '',
        f'Contact.Test reaches {count(lhs)} project declarations. The other side reaches {count(rhs)}. '
        f'The two sides share {count(lhs & rhs)}. Their union has {count(lhs | rhs)} project declarations '
        'including generated ones. No theorem is embedded in the formula.', '',
        'The links open the standalone statement. Generated declarations appear in the '
        '[kernel inventory](probes/declarations.jsonl).', '',
        '| Declaration | Contact.Test | Equivalent | Links | Repeat.Law | Original module |',
        '| --- | --- | --- | --- | --- | --- |']
    ns = []
    seen = set()
    for i, line in enumerate((ROOT/'proofs/Datum.lean').read_text().splitlines(),1):
        if line.startswith('namespace '):
            ns.extend(line.split()[1].split('.'))
        if line.startswith('end '):
            parts = line.split()[1].split('.')
            require(ns[-len(parts):] == parts, ('scope',i))
            del ns[-len(parts):]
        m = re.match(r'^(def|structure|inductive|abbrev) ([\w.]+)',line)
        if not m or not ns:
            continue
        name = '.'.join(ns+[m.group(2)])
        require(name in lhs|rhs and name not in seen, ('input',name))
        seen.add(name)
        flags = ' | '.join('yes' if name in c else '–' for c in closures)
        text.append(f"| [{m.group(2)}](proofs/Datum.lean#L{i}) | {flags} | {rows[name]['module']} |")
    require(not ns, 'unclosed namespace')
    return '\n'.join(text)+'\n'

def check_index(fresh, report, replay):
    from probes.query import index, walk
    path = ROOT/'probes/declarations.jsonl'
    if replay:
        env = dict(os.environ, LEAN_SYSROOT=str(SYS),
            LEAN_PATH=str(fresh)+':'+(ROOT/'lean_path.txt').read_text().strip())
        env.pop('LEAN_SRC_PATH', None)
        output = subprocess.check_output([str(LEAN),'-DwarningAsError=true','-R',str(ROOT),
            'probes/Inventory.lean'],cwd=ROOT,env=env)
        require(output == path.read_bytes(), 'changed declaration inventory')
    rows = index()
    require(guide(rows,report['owned_modules'],report)==(ROOT/'Declarations.md').read_text(), 'stale guide')
    require(input_guide(rows)==(ROOT/'Inputs.md').read_text(),'stale input guide')
    with path.open() as f:
        require(sum(1 for _ in f)==len(rows),'duplicate declaration')
    require(set(rows)==set(report['all_theorems']['submitted']), 'incomplete combined graph')
    require(all(v['type'] and v['kind'] not in ('axiom','quotient') and
                all(k in rows for k in v['uses']) for v in rows.values()), 'dangling edge or primitive')
    for v in report['rows']:
        require(all(rows[v['name']][k]==v[k] for k in ('kind','type','module')), 'statement '+v['name'])
    for label, root in ROOTS.items():
        require(set(walk(rows,root))==set(report[label]['submitted']), 'dependency closure '+label)
    def uses(label, namespace, names):
        sub = set(report[label]['submitted'])
        missing = [name for name in names.split() if namespace+name not in sub]
        require(not missing, (label,missing))
    for label in ('direct','recovery'):
        uses(label, SV, 'criterion forget recover distinction reconstruct calibrate dichotomy failure discrete local_sum negative_square binary_fast pulse silent zero_fast recover_spine')
        uses(label, PRIOR, 'analyse write recover reflect criterion normal_commutes density')
    uses('direct', SV, 'select fold verified')
    uses('direct', PRIOR, 'unique compare select fold')
    uses('direct', OLD, 'criterion select along actions hits signed coordinates')
    uses('witness', SV, 'recover distinction reconstruct')
    uses('witness', FM+'Euclid.', 'failed_binary failed_contact')
    uses('all_theorems', SV, 'singleton collapse_iff loop_iff nonempty stable only_collapsed decisions exists_iff unmarked')
    for label in ('direct','recovery'):

        sub = set(report[label]['submitted'])
        require(not sub & {AF+'Branches', DR+'Runs', DR+'drive', DR+'universal', DR+'Feedback', DR+'reuse_hit', NS+'Probes.Entries',
            ET+'EdgeDatum', ET+'VisibleMotion', ET+'Reports', ET+'Movable',
            EXT+'Copies', NS+'ReflectionTest.LocalReturn',NS+'SymReturn.Restart'}, 'hidden evaluator or path')
        require(not any(p in '.'+n for n in sub for p in ('.Concise.FieldModel.', '.Concise.ClaudeModel.')),
                'model dependency '+label)
    for name in ('select','criterion','recover','forget','calibrate','failure','distinction','unmarked','decisions'):
        sub = set(walk(rows,SV+name))
        require(not sub & {AF+'Branches',NS+'Probes.Entries', EXT+'Copies', NS+'SymReturn.Restart'},
                'function table dependency '+name)
        require(not sub & {DR+'Runs',NS+'Common.Moving', NS+'Common.DatumTest',NS+'Common.Reporting',
            OLD+'ReadRows',OLD+'Describe',NS+'ContactsTest.PairedLive',NS+'Fibres.Meets',AF+'Focus'},
            'old motion or representation input '+name)
    # Neither sign calibration nor the silent observation may depend on
    # a table, a phase selection, or the previous recognition theorem.
    cal = set(walk(rows,SV+'calibrate'))
    require(not {SV+'Test',PRIOR+'Law',OLD+'Law',NS+'Start',NS+'PhaseImage',NS+'ContactSlide',
                 NS+'OrbitEquation',SEED+'Dual',DR+'Script',NS+'Links',NS+'DualTests',
                 NS+'PlaneTests',NS+'Commute',NS+'DilationTriple'} & cal, 'unexpected calibration dependency')
    require({SV+'zero_fast',SV+'silent',SV+'dichotomy',SV+'failure',SV+'discrete',SV+'local_sum',
             SV+'binary_fast',SV+'negative_square',SV+'next_live'} <= cal,'missing calibration step')
    for n,expected in [(SV+'Test',49),(PRIOR+'Law',55),(OLD+'Law',97)]:
        require(sum(x.startswith('Concise.') for x in walk(rows,n))==expected,'changed input size')
    deps = set()
    for n in SIDES:
        deps.update(walk(rows,n))
    require(len(deps)==122 and len([n for n in deps if n.startswith('Concise.')])==108,
            'changed input coverage')
    require(not any(rows[n]['kind']=='theorem' for n in deps), 'theorem embedded in input')

def predecessor():
    # Verify the prior package and all inherited compiler inputs.
    known = {}
    for folder in (MODEL,):
        data = load(folder/'checkpoint.json')
        require(data['status']=='passed','prior checkpoint')
        for name, digest in data['local_files'].items():
            require(sha(folder/name)==digest, 'earlier source '+name)
        source = dict(data['imports'])
        archive = folder/'builds'/data['archive']
        previous = load(folder/'foundation-progress.json')
        require(sha(archive/'result.json') == previous['receipts'][data['archive']], 'predecessor receipt')
        for file, digest in load(archive/'result.json')['files'].items():
            if file.endswith('.olean'):
                source[str(folder/file)] = digest
        for f,h in source.items():
            require(known.get(f,h)==h, 'inconsistent compiler input '+f)
            known[f] = h
    for f,h in known.items():
        require(sha(f)==h, 'earlier compiler input '+f)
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
    explicit = source_names({r['name']:r for r in rows},mods)
    required = {n for n,(_,_,k) in explicit.items() if k=='theorem'}
    require(len(required)==49 and required <= set(proofs), 'explicit theorem coverage')
    allowed = {'definition','inductive','theorem','constructor','recursor'}
    require({r['kind'] for r in rows}<=allowed and {n for n,(_,_,k) in explicit.items()
            if k!='theorem'}=={SV+x for x in 'Test'.split()}, 'unexpected declaration kinds')
    require(len(proofs)==report['theorem_count'] and len(names)==len(rows)==report['owned_count']
            ==report['declaration_count'], 'declaration count')
    require(report['excluded_count']==0 and not report['excluded'], 'excluded mathematics')
    require({r['module'] for r in rows}==set(mods) and
            all(not r['axioms'] and r['type'] and r['is_theorem']==(r['kind']=='theorem')
                for r in rows), 'missing module, empty type or dependency on axioms')
    metrics = dict(theorems=len(proofs), named_theorems=len(required), proof_helpers=len(proofs)-len(required),
                   definitions=len(definitions), explicit=len(explicit), declarations=len(names),
                   kinds={k:sum(r['kind']==k for r in rows) for k in allowed}, modules=len(mods),
                   excluded_modules=len(blocked), excluded_on_import_path=len(imports & blocked))
    for label in [*ROOTS, 'all_theorems']:
        r = report[label]
        expected = proofs if label=='all_theorems' else {ROOTS[label]:proofs[ROOTS[label]]}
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
        if label in ('direct','recovery'):
            require(not sub.intersection({FM+'Ground',FM+'Extension',FM+'constructedTable'}),
                    'previous model dependency '+label)
        if label == 'all_theorems':
            require(names <= sub and sub==set(report['owned_dependencies']), 'partial replay')
            require(r['verified_memberships']==r['realization_memberships']==r['dependency_theorems']
                    and len(deps)==len(r['verified_memberships']), 'incomplete membership')
            require(NS+'record_in_solutions' in deps and FM+'verify_proof' in deps,
                    'missing recording rules')
        metrics[label] = dict(terms=len(sub), proofs=len(deps), modules=len(owners),
                              memberships=len(r['verified_memberships']), generated=len(gen),
                              realization_memberships=len(r['realization_memberships']))
        print(f"{label}  {len(sub)} declarations, {len(deps)} proofs, "
              f"{len(r['verified_memberships'])} memberships per scope, no family-search dependency")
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
    require(all(sha(ROOT/'probes'/f)==data['files'][f] for f in ('Scope.lean','Scope.log')),
            'missing or changed historical comparison')
    report = load(fresh/'contact-audit.json')
    pins = load(ROOT/'proofs/digests.json')
    require(pins['datum']==sha(ROOT/'proofs/Datum.lean') and pins['lean']==sha(LEAN) and pins['checker']==sha(ROOT/'proofs/Check.lean'), 'checker pin')
    for name, label in [('Direct','direct')]:
        proof = name+'.proof.gz'
        out = name+'.log'
        require(data['files'][proof] == pins[proof] == sha(ROOT/'proofs'/proof), 'standalone input '+proof)
        stats = report[label]
        extra = len(stats['verified_memberships']) + len(stats['realization_memberships'])
        size = stats['checked_size'] + extra
        count = len(stats['dependency_theorems']) + extra
        require(pins[out] == (ROOT/'proofs'/out).read_text() ==
                f'Checked {size} declarations including {count} proofs with no imports, no axioms and trust level zero\n'
                f'Verified {count+1} memberships under the proper incidence test including the recording rule itself\n',
                'standalone count '+name)
    return report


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
    require(archive in progress['receipts'] and len(progress['receipts'])>=2, 'missing repeat build')
    primary = ROOT/'builds'/archive
    report = validate_build(primary,order,graph)
    check_index(primary, report, args.seal or args.rebuild)
    metrics = validate(report,order)
    require(metrics==progress['metrics'], 'incorrect report metrics')
    for name,digest in progress['receipts'].items():
        other = ROOT/'builds'/name
        require(sha(other/'result.json')==digest, 'build record '+name)
        require(sha(other/'contact-audit.json')==progress['report_sha256'], 'report digest '+name)
        if name!=archive:
            require(validate_build(other,order,graph)==report, 'non-reproducible audit')
    imports = check_imports(report,order,known)
    outputs = [m+ext for m in order for ext in ('.olean','.log')]+['contact-audit.json']
    inventory = [r for r in report['rows'] if r['is_theorem']]
    if args.seal:
        for f in outputs:
            shutil.copyfile(primary/f, ROOT/f)
        save(ROOT/'theorems.json',inventory)
    require(load(ROOT/'theorems.json')==inventory, 'inventory')
    for f in outputs:
        require(sha(ROOT/f)==sha(primary/f), 'local output '+f)
    local = ['Inputs.md','Declarations.md','README.md','foundation-progress.json','modules.txt','forbidden.txt','lean_path.txt',
             'lean.sh','build.py','check_entrypoint.py','contact-audit.json','theorems.json']
    local += [m+'.lean' for m in order]+['probes/Scope.lean','probes/Scope.log']
    local += ['probes/Inventory.lean','probes/query.py','probes/declarations.jsonl']
    local += ['proofs/'+name for name in ('Check.lean','Datum.lean','digests.json','recheck.py','negative.py','Direct.proof.gz',
                                           'Direct.log')]
    if args.seal or args.rebuild:
        subprocess.run([sys.executable, '-B', 'proofs/recheck.py'], cwd=ROOT, check=True)
        subprocess.run([sys.executable, '-B', 'proofs/negative.py'], cwd=ROOT, check=True)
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
