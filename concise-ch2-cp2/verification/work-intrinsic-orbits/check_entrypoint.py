"""Verify the motion test, the symmetry classification and the possible comparisons between solutions."""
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
ROOTS = {'direct': NS+'OrbitTest.select_orbits', 'recovery': NS+'OrbitTest.recover',
         'witness': NS+'OrbitTest.recorded_boundary'}
CONTACTS = NS+'ContactsTest.'
FIBRES = NS+'Fibres.'
ROWS = NS+'Escape.'
EX = FM+'Escape.'
MARKS = NS+'Marks.'
REF = NS+'ReflectionTest.'
MOT = NS+'MotionTest.'
RANK = NS+'RankTest.'
TWIST = FM+'Twist.'
SYM = NS+'SymmetryTest.'
ORB = NS+'OrbitTest.'
REQUIRED = {ORB+n for n in """
    UnitFactor.radial action action_factor action_iff action_mark action_sub action_unique
    active_of_lift acts_identity acts_product acts_row after_between all_comparisons
    axis_motion ball_axis between_exists binary_distribute bounded_lpo bounds_iff_disjoint
    bounds_iff_lpo canonical_fixed change_of_comparison common_zero_germ compose_actions
    cone_witness consistent criterion disjoint_lpo distributed_bounds existence first_image
    first_row fixed_image_unique flag_bound_iff germ_sole identity_image image_iff image_of
    input_sample input_unique inverse_cut inverse_gap lift_two motion_single opposite_between
    orbit_wlpo origin_apart output_unique prefix_active recorded_boundary recorded_existence
    recover reflection_square relates_marks repeats report_of_image report_point rotation
    rotation_cancel rotation_contains rotation_iff rotation_image rotation_inverse rotation_mark
    rotation_reflections rotation_unique row_bounds row_cover row_seen rows_iff_invariant
    rows_iff_range seed_of_lift select_orbits send_fixed small_at_origin stationary_zero
    stopped_witness symmetries symmetry_distributed symmetry_lpo target_action to_tested_frame
    two_cover two_iff two_see two_separate unit_motion zero_trace""".split()}
DEFS = {ORB+n for n in 'Acts Between Image Lift Reports Test TwoRows UnitFactor'.split()}
MATCHERS = {ORB+'recorded_boundary.match_1_1'}
HELPERS = set()

def check_inputs(fresh, replay):
    path = ROOT/'probes/Inputs.json'
    if replay:
        env = dict(os.environ, LEAN_SYSROOT=str(SYS),
            LEAN_PATH=str(fresh)+':'+(ROOT/'lean_path.txt').read_text().strip())
        env.pop('LEAN_SRC_PATH',None)
        output = subprocess.check_output([str(LEAN),'-DwarningAsError=true','-R',str(ROOT),
            'probes/Inputs.lean'],cwd=ROOT,env=env)
        require(output == path.read_bytes(), 'changed input dependencies')
    graph = load(path)
    sizes = {'LocalReturn': 79, 'ProbeFrame': 30, 'PathEquation': 52, 'Readout': 50,
             'Test': 117, 'Lift': 61, 'Reports': 56, 'Image': 35, 'Fits': 33,
             'LinkedPair': 21, 'LineMotion': 17, 'JointRead': 59}
    require(len(graph)==len(sizes) and
            {n.split('.')[-1]:len(set(v)) for n,v in graph.items()}==sizes, 'input coverage')
    tested = set(graph[ORB+'Test'])
    for n,deps in graph.items():
        require(n in deps and set(deps)<=tested, 'unexpected input '+n)
    require(not any(n.endswith('.Basis.Still') for n in tested), 'stationary unit assumption')
    forbidden = set("""Acts Between TwoRows UnitFactor Reproduction PreservesRows Window CheckedColumn AxisTest Tested Left Pass UnitLaw Fixed OrderBit Reproduces Rebase Regular Right Returns Included Trace PlaneAt Balance Generator AxisRun Tracks Tag GermInvariant Seen Invariant RangeLaw Compatible
        OrbitSource HasReturn Thin Twin PairedLive PairedRun Matching MarkTest ReturnsAt
        Intersects ReplyAt Replayed EdgeReturn RowTest Meets FrameTest SingleContact Cube Dual CrossDual WholeComparison Full ClosedTable RealizesKernel
        TableLimits Three CentreRoots TwinRepresentative Crossing End Filled Cover Conditions UnitStreams Columns Observed Reading RowQuadrance Recurs Spin
        meaning Restore PointTests PointGround PointTends IntrinsicChart Basis Solution PhaseDatum
        Selected Relabel MovesFrame Determines Distinguishes Recurrent Contacts SignedRatio
        PhaseTests StillReal OneReading Compares NormSign Periodic Comparable AxialPhase""".split())
    require(not forbidden.intersection(n.split('.')[-1] for n in tested), 'selection in test')
    require(not any(n.startswith((FM,'Concise.ClaudeModel.','Mathlib.','Drk.')) for n in tested),
            'field or library in test')
    before = set(load(MODEL/'probes/Inputs.json')[SYM+'Test'])
    require({n.split('.')[-1] for n in before-tested} ==
            set('Test Reproduction Window CheckedColumn PreservesRows'.split()),
            'unexpected retained assumption')
    require(tested-before == {ORB+n for n in ('Test','Lift','Image','Reports')}, 'changed criterion')
    require(REF+'LocalReturn' not in graph[ORB+'Lift'], 'circular dependence')
    print('Verified 12 input traces including the 117 declarations used by Test')

def input_guide(rows):
    graph = load(ROOT/'probes/Inputs.json')
    local = set(graph[REF+'LocalReturn'])
    axis = set(graph[ORB+'Lift'])
    scope = set(graph[ORB+'Test'])
    paths = [ROOT]+[Path(p) for p in (ROOT/'lean_path.txt').read_text().strip().split(':')]
    out = ['# Inputs to the joint criterion', '',
           'This index follows the **type and body of the test**, before using any proof. '
           'The premises are LocalReturn and Lift on the same data. '
           'Each name below is a declaration used to formulate them. '
           'The two columns show which conjunct refers to it, directly or indirectly. '
           'Open a name for its Lean definition.', '',
           'The [complete trace](probes/Inputs.json) has 117 entries. '
           'The return side uses 79, the motion test uses 61, and they share 24. '
           'The final entry is Test itself. '
           'This count concerns the formulation only. The proof has its own [dependency graph](probes/declarations.jsonl).', '',
           '| Name | Return | Lift | Direct project references |',
           '| --- | --- | --- | --- |']
    short = lambda n: n.split('.')[-1]
    core = {n for n in scope if rows[n]['module'].startswith('Init.')}
    auto = {n for n in scope-core if rows[n]['kind'] in ('constructor','recursor')}
    source = scope-core-auto
    require(len({short(n) for n in source})==len(source),'ambiguous input')
    order = [ORB+'Test', REF+'LocalReturn', ORB+'Lift', ORB+'Reports', ORB+'Image', RANK+'Readout']
    for n in order+sorted(source-set(order), key=lambda n: short(n).lower()):
        m = rows[n]['module']
        path = next(d/(m+'.lean') for d in paths if (d/(m+'.lean')).exists())
        pat = r'\b(?:def|structure|abbrev|inductive) (?:[.\w]+\.)?'+short(n)+r'(?![.\w])'
        line, = [i for i,v in enumerate(path.read_text().splitlines(),1) if re.search(pat,v)]
        file = os.path.relpath(path, ROOT)
        deps = ', '.join(sorted(short(k) for k in rows[n]['uses'] if k in source))
        flags = ['yes' if n in branch else '–' for branch in (local,axis)]
        out.append(f'| [{short(n)}]({file}#L{line}) | {flags[0]} | {flags[1]} | {deps or "–"} |')
    out += ['', f'The {len(source)} named inputs above omit the following kernel-level references.', '',
            '* Core logic uses '+', '.join(sorted(core))+'.',
            '* Project constructors and recursors use '+
            ', '.join(sorted('.'.join(n.split('.')[-2:]) for n in auto))+'.']
    return '\n'.join(out)+'\n'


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
    require(input_guide(rows)==(ROOT/"Inputs.md").read_text(), "stale input guide")
    with path.open() as f:
        require(sum(1 for _ in f)==len(rows),'duplicate declaration')
    require(set(rows)==set(report['all_theorems']['submitted']), 'incomplete combined graph')
    require(all(v['type'] and v['kind'] not in ('axiom','quotient') and
                all(k in rows for k in v['uses']) for v in rows.values()), 'dangling edge or primitive')
    for v in report['rows']:
        require(all(rows[v['name']][k]==v[k] for k in ('kind','type','module')), 'statement '+v['name'])
    for label, root in ROOTS.items():
        require(set(walk(rows,root))==set(report[label]['submitted']), 'dependency closure '+label)
    for name, trace in load(ROOT/'probes/Inputs.json').items():
        require(set(walk(rows,name))==set(trace), 'input closure '+name)
    for root in ('recover','select_orbits','orbit_wlpo','bounds_iff_disjoint','all_comparisons',
                 'symmetries','two_iff','repeats','existence','rotation_iff','disjoint_lpo'):
        trace = walk(rows,ORB+root)
        require(not any('.Concise.FieldModel.' in '.'+n or '.Concise.ClaudeModel.' in '.'+n
                        for n in trace), 'model dependency '+root)
    ancestors = walk(rows, ROOTS['recovery'])
    require({SYM+n for n in ('axis_iff','window_iff','observed_iff','window_sole',
                 'edge_unique_at','no_incident_images','incident_distance','rows_iff',
                 'tested_pair','checked_iff','pin_column','window_survival')} <= ancestors.keys(),
            'missing zero tests')
    require({ORB+n for n in ('active_of_lift','lift_two','origin_apart','two_separate',
                 'two_see','two_cover','output_unique','report_of_image','consistent',
                 'first_row','first_image','rows_iff_range','germ_sole')} <= ancestors.keys(),
            'missing motion reductions')
    local = walk(rows,ORB+'rotation_iff')
    simple = walk(rows,ORB+'symmetries')
    require(not {ORB+'TwoRows', SYM+'AxisTest',SYM+'PreservesRows', SYM+'Reproduction',
                 RANK+'UnitLaw', ORB+'Lift'} & local.keys(), 'rotations use global conditions')
    for goal in ('symmetries','two_iff','bounds_iff_disjoint'):
        require(not {SYM+'Reproduction',RANK+'UnitLaw',MOT+'Reproduces',SYM+'Test',
                     ORB+'Lift',ORB+'Test'} & walk(rows,ORB+goal).keys(), 'uses totality '+goal)
    require({ORB+n for n in ('acts_identity','reflection_square','rotation_inverse','rotation_reflections',
             'compose_actions','action_unique','action_iff','rotation_iff','two_cover')} <= simple.keys(),
            'incomplete classification')
    require({ORB+'bounds_iff_disjoint',ORB+'stopped_witness',ORB+'symmetry_lpo'}
            <= walk(rows,ORB+'disjoint_lpo').keys(), 'missing geometric logical implication')
    require(not {FIBRES+'three_columns', NS+'Probes.three_probes_suffice',
                 NS+'Probes.read_full', FIBRES+'flag_function', REF+'select_direct'} & ancestors.keys(),
            'later construction used too early')
    direct = walk(rows,ROOTS['direct'])
    require({RANK+n for n in ('criterion','recover','two_labels','unit_plane','make_plane',
             'norm_formula','square_iff','normalizable','change_direction','rows','coordinates',
             'unique_coordinates','skew_division')} <= direct.keys()
            and {MOT+'select_motion', RANK+'select_rank',SYM+'from_rows',SYM+'recover'} <= direct.keys(), 'direct proof')
    require({ORB+n for n in ('all_comparisons','canonical_fixed','send_fixed','between_exists',
             'action_unique','change_of_comparison','symmetries','lift_two','recover','output_unique')}
             <= direct.keys(), 'incomplete comparison proof')
    require(not {ORB+'binary_distribute', ORB+'bounds_iff_lpo', ORB+'symmetry_distributed',
                 ORB+'symmetry_lpo'} & direct.keys(), 'extra logical hypothesis in direct proof')
    lost = walk(rows,ROOTS['witness'])
    require({ORB+'prefix_active', ORB+'two_cover',ORB+'rows_iff_invariant', ORB+'consistent',
             FM+'MotionModels.obstruction'} <= lost.keys(), 'missing concrete failures')
    require({EX+n for n in ('escape_run','cone_arch','missed_pair','exact_boundary','diagonal_step')}
            <= lost.keys(), 'missing explicit obstruction')
    require({RANK+n for n in ('twisted_table','asymmetric_iff','square_iff',
                 'three_cells','model_asymmetry','model_centre','model_gap')} <= lost.keys()
            and {TWIST+n for n in ('exists_twist','build','no_root','field','anisotropic',
                  'norm_closure','mul_reciprocal')} <= lost.keys(), 'model proof')
    print(f'Verified {len(rows)} declarations and all input and proof dependencies')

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
    require(definitions == DEFS | MATCHERS, 'definition inventory')
    require(REQUIRED | HELPERS == set(proofs), 'critical results')
    require(len(proofs)==report['theorem_count'] and len(names)==len(rows)==report['owned_count']
            ==report['declaration_count']==len(proofs)+len(definitions), 'declaration count')
    require(report['excluded_count']==0 and not report['excluded'], 'excluded mathematics')
    require({r['module'] for r in rows}==set(mods) and
            all(not r['axioms'] and r['type'] and r['is_theorem']==(r['kind']=='theorem')
                for r in rows), 'missing module, empty type or dependency on axioms')
    metrics = dict(theorems=len(proofs), named_theorems=len(REQUIRED), proof_helpers=len(HELPERS),
                   definitions=len(DEFS), matchers=len(MATCHERS), modules=len(mods),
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
            require(not any(p in '.'+n for n in sub
                            for p in ('.Concise.FieldModel.', '.Concise.ClaudeModel.')),
                    'field model dependency '+label)
            require(not any(m.startswith('Cross') for m in owners), 'crossing proof dependency '+label)
            require(not {NS+'crossing_full', NS+'crossing_uniform', NS+'crossing_pair'} & deps,
                    'crossing completion dependency '+label)
            require(not {'DecisionEntry','AlignEntry','CrossEntry','ProbeEntry','ReadingEntry','ContactEntry','FibreEntry','ReflectEntry','MotionEntry','RankEntry','SymEntry','OrbitEntry'} & owners, 'entry dependency '+label)
            require(not {NS+'Probes.'+n for n in ('intrinsic_criterion', 'tested_iff',
                        'read_full', 'function_criterion')} & deps,
                    'previous selection criterion '+label)
            require(not {NS+'Readings.'+n for n in ('selection','selection_function',
                        'selected_unique','selected_pair')} & deps, 'old criterion '+label)
            require({SYM+'Reproduction', SYM+'Window', SYM+'PreservesRows', SYM+'checked_iff',
                     MOT+'Left', MOT+'Pass', RANK+'Readout', ORB+'Lift', ORB+'Reports', ORB+'Image'} <= sub,
                    'missing recovery '+label)
            if label == 'direct':
                require({MOT+n for n in ('Reproduces','Pass','Rebase','Regular','remaining',
                         'trace_iff','regular_iff','range_iff','atlas')} <= sub, 'missing motions '+label)
                require({REF+'AxisRun', MARKS+'Tag', MARKS+'Tracks'} <= sub,
                        'missing matching criterion '+label)
                require({RANK+'Test', MOT+'Test', MOT+'criterion', MOT+'reproduction_iff',
                         REF+'Balance', REF+'select_direct', REF+'local_iff',
                         REF+'LocalReturn'} <= sub, 'missing selection proof')
            require(not {ROWS+k for k in ('EdgeReturn','Replayed','RowTest','select_rows',
                         'force_meets','test_iff')} & sub, 'earlier criterion used '+label)
            if label == 'direct':
                require({FIBRES+'probe_partner', FIBRES+'flag_reads_pair',
                         NS+'Probes.three_probes_suffice'} <= deps, 'missing column transfer')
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
    report = load(fresh/'orbit-audit.json')
    pins = load(ROOT/'proofs/digests.json')
    require(pins['datum']==sha(ROOT/'proofs/Datum.lean') and pins['lean']==sha(LEAN) and pins['checker']==sha(ROOT/'proofs/Check.lean'), 'checker pin')
    for name, label in [('Direct','direct'),('Orbit','all_theorems')]:
        proof = name+'.proof.gz'
        out = name+'.log'
        require(data['files'][proof] == pins[proof] == sha(ROOT/'proofs'/proof), 'standalone input '+proof)
        stats = report[label]
        extra = len(stats['verified_memberships']) + len(stats['realization_memberships'])
        size = stats['checked_size'] + extra
        count = len(stats['dependency_theorems']) + extra
        require(pins[out] == (ROOT/'proofs'/out).read_text() ==
                f'Checked {size} declarations including {count} proofs with no imports, no axioms and trust level zero\n',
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
    require(archive in progress['receipts'] and len(progress['receipts'])>=2, 'missing repeat')
    primary = ROOT/'builds'/archive
    report = validate_build(primary,order,graph)
    check_inputs(primary, args.seal or args.rebuild)
    check_index(primary, report, args.rebuild)
    metrics = validate(report,order)
    require(metrics==progress['metrics'], 'incorrect report metrics')
    for name,digest in progress['receipts'].items():
        other = ROOT/'builds'/name
        require(sha(other/'result.json')==digest, 'build record '+name)
        require(sha(other/'orbit-audit.json')==progress['report_sha256'], 'report digest '+name)
        if name!=archive:
            require(validate_build(other,order,graph)==report, 'non-reproducible audit')
    imports = check_imports(report,order,known)
    outputs = [m+ext for m in order for ext in ('.olean','.log')]+['orbit-audit.json']
    inventory = [r for r in report['rows'] if r['is_theorem']]
    if args.seal:
        for f in outputs:
            shutil.copyfile(primary/f, ROOT/f)
        save(ROOT/'theorems.json',inventory)
    require(load(ROOT/'theorems.json')==inventory, 'inventory')
    for f in outputs:
        require(sha(ROOT/f)==sha(primary/f), 'local output '+f)
    local = ['Inputs.md','README.md','foundation-progress.json','modules.txt','forbidden.txt','lean_path.txt',
             'lean.sh','build.py','check_entrypoint.py','orbit-audit.json','theorems.json']
    local += [m+'.lean' for m in order]+['probes/Scope.lean','probes/Scope.log','probes/Inputs.lean','probes/Inputs.json']
    local += ['probes/Inventory.lean','probes/query.py','probes/declarations.jsonl']
    local += ['proofs/'+name for name in ('Check.lean','Datum.lean','digests.json','recheck.py','Direct.proof.gz',
                                           'Orbit.proof.gz','Direct.log','Orbit.log')]
    if args.seal or args.rebuild:
        subprocess.run([sys.executable, '-B', 'proofs/recheck.py'], cwd=ROOT, check=True)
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
