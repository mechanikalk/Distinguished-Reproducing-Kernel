"""Low-memory text checks only. No Lean, Lake or subprocess calls."""
import hashlib
from pathlib import Path
import re
import sys
from collections import Counter
from history import crosswalk

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'core'))
from prepare import PROJECT, inventory, declarations, require, sha
from row_imports import reachable

VERIFY = PROJECT / 'verification'
LEDGER = VERIFY / 'work-intrinsic-return-row-orbit/proof-index.tsv'
TOP = 'SignedExactReport'

def graph(files):
    search = [Path(s) for s in (HERE.parent/'lean_path.txt').read_text().strip().split(':')]
    roots = [p for p in search if p.is_relative_to(VERIFY)]
    paths = {}
    for directory in [HERE, *roots, PROJECT/'Joint']:
        for p in directory.glob('*.lean'):
            paths.setdefault(p.stem,p)
    table = {}
    pending = list(files)
    while pending:
        name = pending.pop()
        if name in table or name.split('.')[0] in {'Lean','Init'}:
            continue
        require(name.split('.')[0] not in {'Mathlib','Drk','Batteries'},name)
        p = paths.get(name)
        if p is None:
            rel = name.replace('.','/')+'.lean'
            p = next((d/rel for d in roots if (d/rel).is_file()), PROJECT/rel)
        require(p.is_file(),name)
        data = p.read_bytes()
        imports = re.findall(rb'^(?:(?:public|private|meta) )*import +([a-zA-Z_][.\w]*)',data,re.M)
        deps = [i.decode() for i in imports]
        table[name] = (str(p.relative_to(PROJECT)),sha(data),deps)
        pending.extend(deps)
    return table

def prior_names(wanted):
    index = {}
    digest = hashlib.sha256()
    with LEDGER.open('rb') as stream:
        for raw in stream:
            digest.update(raw)
            full, mod, kind, _ = raw.split(b'\t',3)
            name = full.decode().split('.')[-1]
            if name in wanted and not full.startswith(b'_private.'):
                index.setdefault(name,[]).append((full.decode(),mod.decode(),kind.decode()))
    require(digest.hexdigest() == '5f0f9261697833829b6a658ade04141f20c8af24a72265b5bb24e946e20aaea3',
            'changed predecessor ledger')
    return index

def literal_dual(source):
    """Check the surface vocabulary only. Lean still has to elaborate the formula."""
    code = re.sub(r'/\-.*?\-/','',source,flags=re.S)
    require(re.findall(r'^import\s+(\S+)',code,re.M)==['Init'],'literal dual imports')
    start = 'def hs_dual {X : Type} (K : X → X → X → Prop) (x y z : X) : Prop :='
    require(code.count(start)==1,'literal dual arguments')
    body = code.split(start,1)[1].split('#print axioms hs_dual',1)[0]
    names = re.findall(r'\blet\s+(\w+)',body)
    require(names == ['constantRow','edge','row','full','action','quarter','half',
                      'along','motion','hit','coupled'],'literal dual clauses')
    # Fail on arithmetic notation, references to other declarations and
    # any extension of the alphabet beyond binders, lets and logical syntax.
    allowed = set(names) | {'let','X','K','Prop'} | set('abcdijtuvwxyzHJSR')
    unknown = set(re.findall(r'\w+|[^\w\s():{},→∀∃∧∨↔¬]', body.replace(':=', ' '))) - allowed
    require(not unknown, ('literal dual tokens', sorted(unknown)))

def literal_path(source):
    """The single table must supply every term of the path criterion."""
    code = re.sub(r'/\-.*?\-/','',source,flags=re.S)
    start = 'def hs_path_return {X : Type} (K : X → X → X → Prop) : Prop :='
    require(re.findall(r'^import\s+(\S+)',code,re.M)==['Init'],'literal path imports')
    require(code.count(start)==1,'literal path arguments')
    body = code.split(start,1)[1].split('#print axioms hs_path_return',1)[0]
    require(re.findall(r'\blet\s+(\w+)',body)==['motion','central'],'literal path clauses')
    allowed = {'motion','central','let','Prop'} | set('XKMNabcduvxyzpqjk')
    unknown = set(re.findall(r'\w+|[^\w\s():{},→∀∃∧∨↔¬]',body.replace(':=',' '))) - allowed
    require(not unknown,('literal path tokens',sorted(unknown)))
    # A separate endpoint per symmetry would be a weaker test.
    tail = '∀ a b c x y, K a b x → K b c y → ∃ d u v, K d b u ∧ K b d v ∧ ' \
           '∀ M, central M → ∃ j k z, M y j ∧ M v k ∧ K x j z ∧ K u k z'
    require(' '.join(body.split()).endswith(tail),'witness order or path incidence')

def literal_points(source, mirror_source, lemma='hs_point_mirror'):
    """Only point quantifiers and a single table. Keep the same reflected
    diagonal label for the entire column and the same edge for both readings."""
    code = re.sub(r'/\-.*?\-/','',source,flags=re.S)
    require(re.findall(r'^import\s+(\S+)',code,re.M)==['Init'],'point rule imports')
    start = 'def hs_point_return {X : Type} (K : X → X → X → Prop) : Prop :='
    require(code.count(start)==1,'point rule arguments')
    body = code.split(start,1)[1].split('#print axioms hs_point_return',1)[0]
    names = ['edge','link','blank','ray','agree','mirror']
    require(re.findall(r'\blet\s+(\w+)',body)==names,'point rule clauses')
    allowed = set(names) | {'let'} | set('XKabcdeijkostuvwxzy')
    unknown = set(re.findall(r'\w+|[^\w\s():{},=→∀∃∧∨↔¬]',body.replace(':=',' '))) - allowed
    require(not unknown,('point rule tokens',sorted(unknown)))
    require('Prop' not in body and not re.search(r'[∀∃][^,]*[:(]',body),'nonpoint binder')
    # Check that the geometry lemma addresses exactly this incidence
    # diagram after expanding the two local names, including its cut.
    diagram = body.split('let mirror (o x y : X) :=', 1)[1].split('∃ o e y j,', 1)[0]
    expanded = diagram.replace('blank ', 'Origin Q ').replace('agree ', 'Same Q ')
    mirror = mirror_source.split('theorem '+lemma+' ', 1)[1].split(':= by', 1)[0]
    require(('(' + ' '.join(expanded.split()) + ') ↔ IntrinsicSum Q x y o') in
            ' '.join(mirror.split()), 'literal diagram and mirror proof disagree')
    tail = '∃ o e y j, blank o ∧ K o o e ∧ K e e y ∧ mirror o y j ∧ ' \
           '∀ a x, K a e x → ∃ d u v k s t, K d e u ∧ K e d v ∧ mirror o v k ∧ ' \
           'K x y s ∧ K u v s ∧ K x j t ∧ K u k t'
    require(' '.join(body.split()).endswith(tail),'column or simultaneous readings')

def length_readout(files):
    """Check the surface dependencies of the new clauses, separately from their proofs."""
    clauses = {
        'hs_trace': ('SignedTrace', 'am_star IntrinsicSum'),
        'hs_trace_run': ('SignedTraceRun', 'SameRow IntrinsicSum rd_cut am_mul'),
        'hs_cut_trace': ('SignedTraceRun', 'rd_terminal hs_trace_run SameRow'),
        'hs_trace_norm': ('SignedTraceNorm', 'am_mul IntrinsicSum'),
        'hs_contrast': ('SignedContrasts', 'IntrinsicSum hs_pair'),
        'hs_diagonal_data': ('SignedContrasts', 'hs_contrast am_mul hs_trace_norm'),
        'hs_diagonal_read': ('SignedDiagonalRead', 'hs_diagonal_data hs_cut_trace hs_trace am_mul'),
        'hs_from_lengths': ('SignedLengthReturn', 'IntrinsicSum am_mul hs_diagonal_read'),
        'hs_rebuild': ('SignedRebuild', 'hs_unit SameRow Links rw_marked hs_from_lengths hs_dual'),
        'hs_exchange': ('SignedFeedback', 'IntrinsicSum'),
        'hs_follow': ('SignedFeedback', 'SameRow rd_cut IntrinsicSum'),
        'hs_feedback': ('SignedFeedback', 'Origin SameRow hs_follow rd_terminal hs_exchange'),
        'hs_feedback_channel': ('SignedFeedbackChannel', 'hs_feedback IntrinsicSum Origin'),
        'hs_signal': ('SignedSignal', 'Origin SameRow hs_exchange'),
        'hs_signal_turn': ('SignedSignal', 'hs_signal am_mul'),
        'hs_trace_column': ('SignedColumnJoint', 'Aligned IntrinsicSum am_star am_mul hs_cut_trace hs_trace'),
        'hs_transport': ('SignedTransport', 'Origin rpb_test'),
        'hs_reversible': ('SignedReversible', 'Origin rpb_test'),
        'hs_label': ('SignedTransport', 'Aligned hs_transport'),
        'hs_label_move': ('SignedLabelMove', 'hs_label IntrinsicSum'),
        'hs_increment': ('SignedChartChange', 'hs_pair IntrinsicSum am_mul'),
        'hs_chart_action': ('SignedChartAction', 'hs_pair hs_increment am_mul IntrinsicSum'),
        'hs_sections': ('SignedFrameData', 'Aligned'),
        'hs_section_read': ('SignedSectionReturn', ''),
        'hs_pair_order': ('SignedFrameData', 'sc_pair SameRow'),
        'hs_revisit': ('SignedRevisit', 'Dilation Links ProbeHit SameRow'),
        'hs_axis_closure': ('SignedFrameData', 'Aligned Origin sc_pair'),
        'hs_frame_base': ('SignedFrameData', 'Origin Aligned hs_perp_motion Slide Radial Bridge'),
        'hs_frame_input': ('SignedFrameData', 'hs_frame_base hs_axis_closure'),
        'hs_perp_motion': ('SignedFrameData', 'Bridge Aligned'),
        'hs_motion_read': ('SignedMotionReturn', ''),
        'hs_reversing_turn': ('SignedReversingTurn', 'hs_half'),
        'hs_column_rule': ('SignedColumnRule', 'hs_transport Aligned SameRow hs_trace_column am_star IntrinsicSum am_mul hs_turn_column'),
    }
    for name, (module, deps) in clauses.items():
        code = re.sub(r'/\-.*?\-/','', files[module], flags=re.S)
        decl = re.findall(r'^def ' + name + r' .*?(?=^\S|\Z)', code, flags=re.S | re.M)
        require(len(decl) == 1, name + ' definition')
        body = ' '.join(decl[0].split(':=', 1)[1].split())
        tokens = set(re.findall(r'\w+|[^\w\s():{},→∀∃∧∨↔¬]', body.replace('=>', ' ')))
        vocabulary = {t for t in tokens if not re.fullmatch(r'[a-zA-Z_]', t)}
        if '(sign : Bool)' in decl[0].split(':=', 1)[0]:
            vocabulary.discard('sign')
        require(vocabulary - {'True', 'Prop', 'true', 'fun'} == set(deps.split()), (name, vocabulary))
        if name == 'hs_contrast':
            pairs = re.findall(r'hs_pair Q e o true (\w \w) (\w \w) \w', body)
            require(len(pairs) == body.count('hs_pair') == 3 and all(a == b for a,b in pairs),
                    'expected only diagonal evaluations')
        if name == 'hs_rebuild':
            rest = re.sub(r'\b(?:Links|hs_unit) K\b', '', body)
            require(not re.search(r'\bK\b', rest), 'unexpected source table reference')
    print(len(clauses), 'length, reconstruction and response clauses checked at source level.')

def naming_inputs(files):
    """Check the stated premises of the two routes, independently of their proofs."""
    def statement(module,name):
        source = re.sub(r'/\-.*?\-/','',files['SignedName'+module],flags=re.S)
        return ' '.join(source.split('theorem hs_name_'+name,1)[1].split(':=',1)[0].split())

    result = '(WholeComparison K ∧ hs_point_return K) ↔ '
    fixed = '∀ x y z, hs_rebuild K x y z ↔ K x y z'
    require(statement('Input','input') == ': ' + result + '(' + fixed + ') ∧ Thin (Links K) ∧ '
            '∃ e, hs_unit K e ∧ ¬ Links K e e ∧ DistinctAxis (Links K) e', 'original names')
    require(statement('Input','record') == ': ' + result +
            '∃ e o g, pure_record K (pure_record (hs_dual K) (Thin (Links K) ∧ '
            'DistinctAxis (Links K) e ∧ hs_geometry (Links K) e o g K (hs_dual K)))',
            'record with no marked return')
    inputs = statement('Report','from_column').split(' : ∃ (Y : Type)',1)[0]
    require(inputs == '(fixed : ' + fixed + ') (u : hs_unit K e) (off : ¬ Links K e e) '
            '(one : ∀ a, Aligned (Links K) e a → ∀ z t, K a e z → K a e t → z=t)',
            'inputs to separated presentation')
    code = statement('Probes','eight')
    require('∃ F : X → ((X × X × X × X) × (X × X × X × X)) → Prop' in code and
            code.endswith('(SameRow Q x y ↔ v=u)'), 'eight output code')
    print('Original names, recorded premises, scalar column and eight outputs checked at source level.')

def direct_closure(files,table):
    """Keep the two direct proofs independent of the original return on names."""
    modules = reachable(table,'SignedRawTests') & set(files)
    excluded = {m for m in modules if m.startswith(('SignedName','SignedPath','SignedField',
                'SignedHeat','SignedRevisit','SignedPointReport','SignedReport'))}
    require(not excluded, ('old proof or example imported in the direct tests',excluded))
    direct = {m:re.sub(r'/\-.*?\-/','',files[m],flags=re.S)
              for m in modules if m.startswith('SignedRaw')}
    for module,source in direct.items():
        require(not re.search(r'\b(?:ReturnsAt|WholeComparison|Start|Spine|Thin|DistinctAxis|'
                              r'rw_indexed|rw_codes|rw_construct|hs_name_\w+|hs_geometry)\b',source),
                module + ' uses an old premise')
    statement = direct['SignedRawTests'].split('theorem hs_raw_fixed ',1)[1].split(':= by',1)[0]
    require(' '.join(statement.split()) ==
            '(pop : ∃ x y z, K x y z) (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z) : '
            'hs_point_return K ∧ hs_path_return K','original carrier and hypotheses')
    literal_points(files['SignedLiteralPoints'],direct['SignedRawMirror'],'hs_raw_mirror')
    roots = [(m,src.count('rr_root')) for m,src in direct.items() if 'rr_root' in src]
    require(roots == [('SignedRawProduct',1)], ('square root dependency',roots))
    coupled = direct['SignedRawBoth'].split('theorem hs_raw_coupled ',1)[1].split(':= by',1)[0]
    require('∃ d n u v q r, IntrinsicSum Q d n o' in coupled and
            '∀ {i j p t l m}, IntrinsicSum Q a i o → IntrinsicSum Q c j o' in coupled,
            'expected opposite closing points and reflected outer endpoints')
    print(len(direct),'direct modules checked for named return inputs and square root use.')

def check():
    files = {p.stem:p.read_text() for p in sorted(HERE.glob('*.lean'))}
    literal_dual(files['SignedLiteralDual'])
    literal_path(files['SignedLiteralPath'])
    literal_points(files['SignedLiteralPoints'],files['SignedPathMirror'])
    length_readout(files)
    naming_inputs(files)
    rows = inventory(files)
    local, uses, counts = {}, {}, Counter()
    for module, source in files.items():
        require(not re.search(r'\b(axiom|admit|unsafe|sorry|sorryAx|partial|noncomputable|extern|'
                              r'implemented_by|native_decide|propext|funext|Classical|classical|Quot|'
                              r'simp|omega|rw|aesop|ring)\b',source),module)
        for full, (line, kind, _) in declarations(source).items():
            name = full.split('.')[-1]
            require(name.startswith(('hs_','hp_')) and name not in local, name)
            counts[kind] += 1
            local[name] = (module,line)
        names = set(re.findall(r'\b(?:[a-z]+_\w+|rball|Aligned|SameRow|IntrinsicSum|edgeReturn|Links|Equivalent|ConstantRow|Origin|Radial|Bridge|KernelEdges|Chain|Reverse|TableAction|KeepsLabels|TableSelected|PeriodFour|Slide|Same|Parallel)\b',source))
        if module.startswith('SignedExact'):
            code = re.sub(r'/\-.*?\-/','',source,flags=re.S)
            names.update(re.findall(r'\b(?:LineMotion|ProbeSum|ReadsBit|VerifiedBit|AtBit|AtUnit|'
                                    r'DistinctAxis|FullReply|WholeComparison|ReturnsAt|Productive|Batch|Expands|'
                                    r'Continues|Decays|Response)\b',code))
            names.update(re.findall(r'\bGrowth\.(Step|Seen)\b',code))
        if module == 'SignedExactExample':
            names.discard('all_goals')
        if module in {'SignedUnitGrowth','SignedBeforeReport'}:
            names.update(re.findall(r'\bBatch\b',source))
        if module.startswith('SignedShift'):
            names.update(re.findall(r'\bDetects\b',source))
        if module in {'SignedStartAxis','SignedHeatAxis','SignedRevisit','SignedStages','SignedExactBridge',
                      'SignedRevisitReturn','SignedHeatFailures','SignedReport'} or module.startswith(('SignedPath','SignedPoint','SignedName','SignedRaw','SignedOrbit','SignedRay')):
            code = re.sub(r'/\-.*?\-/','',source,flags=re.S)
            if module.startswith('SignedRay'):
                names.update(re.findall(r'\bLineMotion\b',code))
            if module.startswith('SignedOrbit'):
                names.update(re.findall(r'\b(?:LineMotion|Covers)\b',code))
                names.update(re.findall(r'\b(?:LineMotion|Bridge)\.(aligned|origin)\b',code))
            if module.startswith(('SignedName','SignedRaw')):
                names.update(re.findall(r'\b(?:DistinctAxis|Thin|Datum)\b',code))
            names.update(re.findall(r'\b(?:Start|ReturnsAt|Batch|Expands|Dilation|SameProbes|'
                                    r'ProbeHit|Agree|RightScale|Dual|Continues|Decays|Response|persistence|'
                                    r'CentralMotion|WholeComparison|UnitFactor|Transport|Adjoint|ProjectiveScale|Abelian)\b',code))
        uses[module] = names - {'set_option','resolve_left','resolve_right'}
        stripped = re.sub(r'/\-.*?\-/','',source,flags=re.S)
        stack = []
        for c in stripped:
            if c in '⟨([{':
                stack.append(c)
            if c in '⟩)]}':
                require(stack and stack.pop() == dict(zip('⟩)]}','⟨([{'))[c],module)
        require(not stack,module)
    table = graph(files)
    direct_closure(files,table)
    require(set(files) <= reachable(table,TOP),'disconnected modules')
    # The branch deriving the old shift and paths must stand on its own.
    # This checks module reachability and explicit tokens, not proof terms.
    forward = {'SignedFrameData', 'SignedSlideBalance', 'SignedPencilPaths', 'SignedFrameShift'}
    forward.update({'SignedRootRead','SignedRootCorner', 'SignedCrossing',
                    'SignedCrossFactor', 'SignedCrossRoots'})
    require(reachable(table,'SignedFrameShift') & set(files) == forward,
            'unexpected signed imports in frame construction')
    exchange = {'SignedOrbitExchange','SignedOrbitForce','SignedOrbitFrame'}
    require(reachable(table,'SignedOrbitFrame') & set(files) == forward | exchange,
            'the two-comparison construction must precede all recovered tables and models')
    require(table['SignedOrbitExchange'][2] == ['SignedFrameData'],
            'unexpected import in two-comparison test')
    clause = files['SignedOrbitExchange'].split('def hs_interchange ',1)[1].split('/--',1)[0]
    require(' '.join(clause.split()) ==
            '(Q : X → X → Prop) (e : X) := '
            'let carries (x y u v : X) := ∃ H G, pmv_pair Q H G ∧ H x u ∧ G y v '
            '∀ a, Aligned Q e a → Origin Q a ∨ ∃ u v, carries e v u e ∧ carries u v a e',
            'two independent pairs must share the exact middle row and column')
    direct = files['SignedOrbitForce'].split('theorem hs_orbit_closure',1)[0]
    require('hs_axis_closure' not in direct and 'hs_closure_roots' not in direct,
            'unexpected closure premise in the direct motion argument')
    for module in exchange | {'SignedOrbitAnywhere','SignedOrbitTables'}:
        require('rr_root' not in files[module], module + ' calls scalar root extraction')
    ray = {'SignedRayGrid','SignedRayContact','SignedRayTransport'}
    require(reachable(table,'SignedRayGrid') & set(files) ==
            forward | (exchange - {'SignedOrbitFrame'}) | ray,
            'unexpected dependencies in the unscaled grid')
    require('SignedRayTriangle' not in reachable(table,'SignedRayEvery'),
            'the counterexample must stay independent of the direction proof')
    clause = files['SignedRayGrid'].split('def hs_ray_frame ',1)[1].split('/--',1)[0]
    prior = files['SignedFrameData'].split('def hs_frame_base ',1)[1].split('/--',1)[0]
    level = '(Q e e ∨ ∃ n, N n o ∧ Q n e) ∧'
    before_turn,turn = prior.replace(level,'').strip().rsplit('∀ x, Q x e',1)
    expected = before_turn + '(∀ x, Q x e' + turn + ') ∧ hs_interchange Q e'
    require(level in prior and ' '.join(clause.split()) == ' '.join(expected.split()),
            'only remove the prescribed level and retain the two placements')
    def ray_statement(module, theorem):
        body = files['SignedRay'+module].split('theorem hs_ray_'+theorem+' ',1)[1]
        return ' '.join(body.split(':= by',1)[0].split())

    require(ray_statement('Report','input') ==
            ': ((∃ e o f R N, hs_ray_frame Q e o f R N) ∧ '
            '(¬ ∀ x y, Aligned Q x y → ¬ Q x y)) ↔ ∃ i K L, rax_solution Q i K L',
            'unmarked input or solution changed')
    require(ray_statement('Every','every') ==
            ': (∃ o f R N, hs_ray_frame Q e o f R N ∧ ¬ Aligned Q e f) ↔ '
            '(∃ i K L, rax_solution Q i K L) ∧ ¬ Origin Q e',
            'all live directions must be recovered')
    middle = ray_statement('Middle','middles')
    require(middle.startswith('(frame : hs_ray_frame Q e o f R N) '
            '(some : ¬ ∀ x y, Aligned Q x y → ¬ Q x y) : ∃ i j k z d M D P,') and
            '¬ SameRow Q i j ∧ Aligned Q e k ∧ Q k e' in middle and
            '∀ t, Q t e → ∀ u, (∃ v, (∃ A B, pmv_pair Q A B ∧ A e u ∧ B v e) ∧ '
            '(∃ A B, pmv_pair Q A B ∧ A u t ∧ B v e)) ↔ Aligned Q e t ∧ '
            '(SameRow Q i u ∨ SameRow Q j u)' in middle and
            middle.endswith('ap_value Q i z u u i ∧ ∃ K L, rax_solution Q u K L'),
            'check both middle rows in the same chart and both placements')
    print('Unscaled frame, two possible middle rows and all starting directions checked in source.')
    for module in ray:
        require(not re.search(r'\b(?:hs_frame_base|hs_frame_input|hs_axis_closure|'
                              r'hs_frame_restore|un_select|rr_root)\b',files[module]),
                module + ' calls an earlier admission or normalization rule')
    shift = {'SignedShift'+suffix for suffix in
             ('Plane','Forward','Inverse','Lines','Slide','Return','Corner','Reading','Back','Point')}
    require(reachable(table,'SignedShiftPoint') & set(files) ==
            forward | {'SignedRayTransport'} | shift,
            'unexpected local imports in the pointwise slide construction')
    site = files['SignedShiftSite'].split('def hs_shift_site ',1)[1].split('theorem ',1)[0]
    require(' '.join(site.split()) == ' '.join(clause.replace('(R N :', '(R :').replace(
            'Slide Q f N ∧ N o e','¬ Aligned Q e f').split()), 'unexpected site condition')
    plane = files['SignedShiftPlane'].split('def hs_shift_plane ',1)[1].split('/--',1)[0]
    plain = '∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a'
    require(' '.join(plane.split()) == ' '.join(site.replace('hs_interchange Q e',plain).split()),
            'the geometric plane needs only ordinary access on the axis')
    local_plane = files['SignedShiftPlane'].split('def hs_local_plane ',1)[1].split('theorem ',1)[0]
    require(' '.join(local_plane.split()) == ' '.join(plane.replace('hs_perp_motion Q R',
            '(Bridge Q Q R ∧ sx_quiet Q f e)').split()), 'only one placement must be perpendicular')
    code = re.sub(r'/\-.*?\-/','',files['SignedShiftCorner'],flags=re.S)
    tests = ' '.join(code.split('def hs_shift_corner ',1)[1].split('theorem ',1)[0].split())
    args = '(Q : X → X → Prop) (e o f x y : X) := '
    require(tests == args + 'Same Q f x y ∧ ∀ k, ¬ Origin Q k → Same Q k o x → Same Q k e y '
            'def hs_shift_point ' + args + 'hs_shift_corner Q e o f x y ∧ '
            '∀ a b, ¬ Aligned Q e a → hs_shift_corner Q e o f a b → '
            '∀ k, ¬ Origin Q k → Same Q k x a → Same Q k y b', 'point conditions changed')
    def shift_statement(module,theorem):
        body = files['SignedShift'+module].split('theorem hs_shift_'+theorem+' ',1)[1]
        return ' '.join(body.split(':= by',1)[0].split())
    base = 'hs_shift_site Q e o f R'
    unmarked = 'hs_local_plane Q e o f R'
    test = '∀ x, ∃ y, hs_shift_point Q e o f x y'
    require(shift_statement('Point','generated') == '(s : '+unmarked+') (all : '+test+') : '
            'Slide Q f (hs_shift_point Q e o f) ∧ hs_shift_point Q e o f o e',
            'a slide must follow from forward point existence with ordinary access')
    require(shift_statement('Point','laws') == '(s : '+unmarked+') (all : '+test+') : '
            'let F := hs_shift_point Q e o f ∀ x y, (Chain F (Reverse F) x y ↔ SameRow Q x y) ∧ '
            '(Chain (Reverse F) F x y ↔ SameRow Q x y)', 'both inverse composites on rows')
    require('SignedShiftFive' not in reachable(table,'SignedShiftPoint'),
            'five-point example entered the general proof')
    require(shift_statement('Report','input') == ': (∃ e o f R, '+base+' ∧ ('+test+')) ↔ '
            '∃ i K L, rax_solution Q i K L', 'point rule equivalence')
    require(shift_statement('Report','iff') == '(s : '+base+') : '
            '(∃ i K L, rax_solution Q i K L) ↔ '+test, 'test on every site')
    print('Point condition, derived slide and unmarked existence checked in source.')
    col = {'SignedCol'+suffix for suffix in
           ('Literal','Data','Orbit','Rows','Rich','Unique','Parallel','Motion','Free','Axes')}
    require((reachable(table,'SignedColFree') | reachable(table,'SignedColAxes')) & set(files) ==
            (reachable(table,'SignedShiftPoint') & set(files)) | col,
            'unexpected signed dependency in collinearity or change of reference')
    for module in shift | col:
        require(not re.search(r'\b(?:hs_interchange|hs_shift_site|hs_shift_frame|hs_orbit_\w+|'
                              r'hs_shift_iff|hs_ray_frame|hs_ray_iff|rr_root)\b',files[module]),
                module + ' invokes the shared column or the admission rule')
    lit = re.sub(r'/\-.*?\-/','',files['SignedColLiteral'],flags=re.S)
    require(re.findall(r'^import\s+(\S+)',lit,re.M)==['Init'],'literal collinearity imports')
    body = ' '.join(lit.split('def hs_col ',1)[1].split('#print axioms',1)[0].split())
    require(body == '(Q : X → X → Prop) (x y z : X) := '
            'let radial (a b : X) := (∀ t, Q a t ↔ Q b t) ∨ ¬ ∃ t, Q a t ∧ Q b t '
            '(radial x y ∧ radial x z ∧ radial y z) ∨ ∃ t, Q x t ∧ Q y t ∧ Q z t '
            'def hs_col_action (Q G : X → X → Prop) := '
            '(∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧ '
            '∀ {x y z a b c}, G x a → G y b → G z c → (hs_col Q x y z ↔ hs_col Q a b c)',
            'the collinearity test must use only the contact predicate and logical syntax')
    def col_statement(module,name):
        text = files[module].split('theorem '+name+' ',1)[1].split(':= by',1)[0]
        return ' '.join(text.split())
    move = '(∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z)'
    single = '(∃ G, hs_col_action Q G ∧ ∀ x y, G x y → ∃ z, ¬ hs_col Q x y z)'
    require(col_statement('SignedColFree','hs_col_collective') ==
            '(s : '+unmarked+') : '+move+' ↔ '+single, 'collective and common motion')
    unmarked = 'hs_shift_plane Q e o f R'
    require(col_statement('SignedColReport','hs_col_joint') ==
            ': ((∃ e o f R, '+unmarked+') ∧ '+move+' ∧ (∃ k, ¬ Origin Q k ∧ hs_interchange Q k)) '
            '↔ ∃ i K L, rax_solution Q i K L', 'independent witnesses in the joint test')
    require(col_statement('SignedColReport','hs_col_missing').endswith(
            unmarked+' ∧ hs_interchange Q e ∧ ¬ '+move), 'five-point obstruction')
    require(col_statement('SignedFieldCol','hs_field_col_missing').endswith(
            '(∃ R, hs_shift_plane Q pe po pf R) ∧ '+move+' ∧ '
            '(∀ k, ¬ Origin Q k → ¬ hs_interchange Q k) ∧ ¬ ∃ i K L, rax_solution Q i K L'),
            'field obstruction at every live mark')
    print('Collinearity, ordinary access, unmarked joint criterion and both obstructions checked in source.')
    early_alt = {'SignedAlt'+suffix for suffix in ('Balance','Order','Corner','Grid')}
    order_imports = (reachable(table,'SignedColFree') | reachable(table,'SignedColAxes')) & set(files)
    require(reachable(table,'SignedAltOrder') & set(files) ==
            order_imports | {'SignedAltBalance','SignedAltOrder'},
            'order must precede the shared column')
    require(reachable(table,'SignedAltGrid') & set(files) ==
            order_imports | early_alt | {'SignedOrbitExchange','SignedOrbitForce'},
            'the incidence construction must precede all recovered tables and charts')
    require(reachable(table,'SignedAltReturn') & set(files) ==
            (reachable(table,'SignedAltGrid') & set(files)) | {'SignedAltReturn','SignedAltRectangle'},
            'no backwards direction or example in the forward proof')
    require(reachable(table,'SignedAltRectangle') & set(files) ==
            (reachable(table,'SignedOrbitForce') & set(files)) | {'SignedAltRectangle'},
            'the simultaneous test must precede the slides and plane')
    rectangle = files['SignedAltRectangle'].split('def hs_rectangle ',1)[1].split('theorem ',1)[0]
    require(' '.join(rectangle.split()) == '(Q : X → X → Prop) (e : X) := '
            'let step (v x y : X) := ∃ H G, pmv_pair Q H G ∧ H x y ∧ G v e '
            '∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨ '
            '∃ u v p q t, step v e u ∧ step v u a ∧ step q e p ∧ step q p b ∧ '
            'step v p t ∧ step q u t', 'the six placements must share the same column names and corner')
    rect_goal = ': ((∃ e o f, (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ R, Bridge Q Q R ∧ R f e) ∧ '
    rect_goal += 'sx_quiet Q f e ∧ ¬ Aligned Q e f ∧ (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧ '
    rect_goal += '(∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧ hs_rectangle Q e) ∧ '
    rect_goal += move+') ↔ ∃ i K L, rax_solution Q i K L'
    require(col_statement('SignedAltReport','hs_rectangle_joint') == rect_goal,'joint corner criterion')
    joint = ': ((∃ e o f R, hs_local_plane Q e o f R) ∧ '+move+' ∧ ' + \
            '(∃ k, ¬ Origin Q k ∧ hs_interchange Q k) ∧ ' + \
            '(∃ S x y, hs_sections Q S ∧ S x y)) ↔ ∃ i K L, rax_solution Q i K L'
    require(col_statement('SignedAltReport','hs_alt_joint') == joint,'four independent tests')
    section = files['SignedFrameData'].split('def hs_sections ',1)[1].split('/--',1)[0]
    require(' '.join(section.split()) == '(Q R : X → X → Prop) := '
            '(∀ y, ∃ t, ∀ x, R x y ↔ Q x t) ∧ (∀ x, ∃ t, ∀ y, R x y ↔ Q y t) ∧ '
            '∀ x y, Aligned Q x y → ¬ R x y', 'only bilateral slices and empty radial pairs')
    # Follow explicit local identifiers at declaration granularity. Some of the same
    # files contain the older and stronger route, so imports alone cannot test this.
    def trace_signed(root):
        seen = set()
        pending = [root]
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            mod,line = local[name]
            chunk = '\n'.join(files[mod].splitlines()[line-1:])
            chunk = re.split(r'(?m)^(?:theorem |def |abbrev |inductive |#print axioms )',chunk,2)[1]
            chunk = re.sub(r'/\-.*?\-/','',chunk,flags=re.S)
            require(chunk.split(maxsplit=1)[0] == name, (name,mod,line))
            pending.extend(re.findall(r'\b(?:hs|hp)_\w+',chunk))
        return seen
    for mod in ('SignedExactScan','SignedExactExchange'):
        require(re.findall(r'^import (\S+)', files[mod], re.M) == ['Init'], mod+' literal imports')
    exchange_literal = ' '.join(files['SignedExactExchange'].split())
    require('∀ a, along e a → blank a ∨ ∃ H J u, pair H J ∧ H e u ∧ H u a' in exchange_literal and
            '∀ H J A B, pair H J → pair A B → ∀ x u y v z, (x=e ∨ x=o) → '
            'H x u → A u y → A x v → H v z → z=y' in exchange_literal,
            'single target, repeated action or equality at both starting names changed')
    require('∀ i, middle i → ∃ f K L,' in files['SignedExactExchangeReturn'],
            'record all admitted middle points')
    plane = trace_signed('hs_focus_plane')
    require({'hs_focus_unique','hs_focus_cover','hs_focus_hom','hs_focus_rich'} <= plane,
            'missing proof of the second direction or column separation')
    require(not {'hs_shift_plane','hs_local_forget','hs_shift_test','hs_shift_turn',
                 'hs_col_transitive','hs_perp_motion','hs_rectangle'} & plane,
            'the unmarked argument took a shortcut through the stronger geometry')
    for root in ('hs_before_bound','hs_unit_depth'):
        route = trace_signed(root)
        require({'hs_focus_unique','hs_focus_cuts','hs_rectangle_single'} <= route, root)
        require(not {'hs_report','hs_face','hs_unit_select','hs_focus_plane',
                     'hs_unit_growth','hs_focus_forward','hs_rebuild','hs_before_actions'} & route, root)
        if root == 'hs_before_bound':
            require({'hs_unit_change','hs_unit_transport','hs_before_nonflat'} <= route and
                    not {'hs_unit_trial','hs_unit_outside'} & route, root)
        print(root, len(route), 'local names. No return solution or cubic in the local proof trace.')
    compare = trace_signed('hs_before_one')
    require({'hs_before_iff','hs_before_origin','hs_before_read','hs_rebuild_unique'} <= compare,
            'one-reading test omitted admission, incidence or the constant row')
    require({'hs_unit_escape','hs_unit_rise'} <= trace_signed('hs_unit_growth'),
            'missing strict comparison or finite elimination')
    exact = trace_signed('hs_exact_depth')
    require({'hs_exact_joint','hs_exact_factor','hs_exact_return','hs_exact_trial','hs_unit_bound',
             'hs_focus_cuts','hs_unit_transport'} <= exact, 'missing direct unit comparison or joint bound')
    require(not {'hs_before_bound','hs_before_actions','hs_before_nonflat','hs_unit_trial',
                 'hs_exact_example','hs_exact_faces','hs_focus_forward','hs_face'} & exact,
            'a stronger assumption entered the scale argument')
    combined = trace_signed('hs_exact_bound')
    require({'hs_exact_placement','hs_exact_directions','hs_exact_access','hs_exact_compare',
             'hs_exact_fold','hs_exact_index','hs_rectangle','hs_unit_bound','hs_focus_cuts'} <= combined,
            'combined comparison omits the shared placements or the unit argument')
    require(not {'hs_exact_origin','hs_exact_intrinsic','hs_exact_joint','hs_exact_graph',
                 'hs_exact_example','hs_exact_faces','hs_before_actions','hs_face'} & combined,
            'unexpected symmetry, zero probe or face in the combined comparison')
    print(len(combined), 'local names in the two-sided unit and placement argument.')
    for name in ('SignedExactExample', 'SignedExactFour'):
        require(name not in reachable(table,'SignedExactBridge'), 'example in scale proof')
    whole = trace_signed('hs_exact_recover')
    require({'hs_exact_whole','hs_exact_unit_rows','hs_exact_twice','hs_exact_stable',
             'hs_exact_input','hs_exact_rebuild','hs_scale_table'} <= whole, 'recovery of multiplication')
    for root in ('hs_exact_recover','hs_exact_probe_iff','hs_exact_coherent'):
        route = trace_signed(root)
        require(not {'hs_rectangle','hs_exact_placement','hs_exact_intrinsic',
                     'hs_exact_example','hs_exact_four','hs_exact_graph','hs_exact_faces',
                     'hs_unit_bound','hs_exact_access'} & route, root + ' uses a stronger input')
    require('hs_scale_table' not in trace_signed('hs_exact_coherent'), 'mixed witnesses in one motion')
    require('hs_scale_table' not in trace_signed('hs_exact_probe_iff'), 'whole table in answer probe')
    require({'hs_exact_recover','hs_unit_bound'} <= trace_signed('hs_exact_whole_bound'),
            'whole comparison detached from upper bound')
    inverse = trace_signed('hs_exact_invert')
    require({'hs_exact_whole','hs_exact_reflection','hs_exact_cancel_input',
             'hs_exact_roundtrip'} <= inverse and
            not {'hs_rectangle','hs_face','hs_exact_example'} & inverse,
            'inverse laws detached from the comparison or using a stronger input')
    ortho = trace_signed('hs_exact_orthogonal')
    require({'hs_mate','hs_exact_whole','hs_exact_mate_zero','hs_exact_flat_sum',
             'hs_exact_constant_hit','hs_exact_zero_column','hs_exact_saturated'} <= ortho and
            not {'hs_rectangle','hs_face','hs_exact_invert','hs_exact_quarter'} & ortho,
            'orthogonality must use mutual reconstruction without placements or a quarter turn')
    require({'hs_exact_roots','hs_rectangle'} <= trace_signed('hs_exact_quarter'),
            'the comparison proof must expose the placement condition')
    row_cycle = trace_signed('hs_exact_row_cycle')
    require({'hs_exact_marked_cycle','hs_exact_quarter','hs_exact_roots'} <= row_cycle and
            not {'hs_rectangle_all','hs_face','hs_exact_example'} & row_cycle,
            'row cycle should use the two paths directly')
    marked = files['SignedExactBridge'].split('theorem hs_exact_marked_cycle ',1)[1].split('#print axioms',1)[0]
    require(marked.startswith('(w : rw_marked Q e o f M D P) :') and
            'theorem hs_exact_row_cycle (h : Concise.ContactInput.rows Q) :' in marked and
            all(word in marked for word in ('ah_reverse w','an_distinct w','an_left w',
                                           '(an_group w).inverse e','rw_literal.mp h')),
            'missing suppliers of the mixed product or the opposite of the unit')
    require('theorem hs_exact_datum (h : Concise.ContactInput.datum Q) :' in marked and
            'hs_exact_marked_cycle' in trace_signed('hs_exact_datum') and
            all(term in marked for term in ('(rw_joint.mp (op_prior.mpr h)).1','rax_exists w',
                                           'rd_three w','rd_no_four w')),
            'original datum route lost a supplier')
    require({'hs_exact_roots','hs_exact_start_unit','hs_exact_start_placements'} <=
            trace_signed('hs_exact_return_placements') and
            all(term in marked for term in ('cx_ab st','script_sign_squares_iff r',
                'positive_cycle_iff r','ordered_cycle_products r','mi_quarter_full r')),
            'placement reduction missing earlier joint constraints')
    sign = marked.split('theorem hs_exact_start_sign ',1)[1].split('theorem ',1)[0]
    require(sign.startswith('(st : Start Q e f o) :') and
            all(term in sign for term in ('joint_degree_minus p','pure_axis_pair st','radial_row_pin p'))
            and not re.search(r'\b(?:rw_marked|rax_solution|hs_rectangle|cor_roots)\b',sign),
            'the self-inverse coefficient should require only Start')
    require({'hs_exact_start_sign','hs_exact_start_placements','hs_exact_quarter'} <=
            trace_signed('hs_exact_start_cycle'), 'lost Start suppliers')
    require('hs_exact_datum' in trace_signed('hs_exact_witness') and
            'obtain ⟨Y,R,h⟩ := sgl_exists' in marked, 'missing existence supplier')
    select = trace_signed('hs_exact_selected_model')
    require({'hs_exact_select','hs_exact_decode','hs_exact_equations','hs_exact_criterion',
             'hs_exact_marked_cycle','hs_input_faces','hs_both_inputs'} <= select,
            'selection and contact recovery must use the same two tables')
    sel = files['SignedExactSelection']
    require('theorem hs_exact_select (h : Concise.ContactInput.datum Q) :' in sel and
            'theorem hs_exact_selected_model :' in sel and
            all(t in sel for t in ('rax_literal w','rax_formula w','rax_degree w',
                'rd_terminal_iff','rax_rigid w','rw_comparison.mp','rw_comparison.mpr',
                'rax_register','au_chain_iff','un_support.mp atMark','sgl_exists')),
            'incomplete datum, selection, uniqueness or membership route')
    require({'hs_exact_recover','hs_rectangle','hs_exact_kernel_roots',
             'hs_exact_ambiguous'} <= trace_signed('hs_exact_example'),
            'example lost its internal comparison, missing root or conflicting dual readings')
    print(len(whole), 'local names to recover multiplication without the placement test.')
    require('hs_exact_return' in trace_signed('hs_exact_record'), 'scale classification missing from record')
    print(len(exact), 'local names on the exact scale and cut route. No general action premise.')
    first = trace_signed('hs_alt_order')
    require({'hs_sections','hs_local_any','hs_shift_generated'} <= first and
            not {'hs_interchange','hs_orbit_roots'} & first, 'section balance depends on roots')
    route = trace_signed('hs_alt_forward')
    require({'hs_alt_corner','hs_alt_order','hs_orbit_roots','hs_order_grid','hs_access_step'} <= route,
            'missing one of the simultaneous constraints')
    require(not {'hs_shift_plane','hs_shift_site','hs_perp_motion','hs_col_joint',
                 'hs_alt_sections','hs_perp_exists','hs_pencil_balance','hs_phase_forced'} & route,
            'old perpendicular condition entered the new route')
    print(len(first),'local declarations through order and',len(route),
          'through the forward proof by source names. No global perpendicular motion on that route.')
    mixed = trace_signed('hs_rectangle_forward')
    require({'hs_rectangle','hs_rectangle_order','hs_rectangle_squares','hs_alt_phase',
             'hs_orbit_axes','hs_shift_generated'} <= mixed, 'missing steps in the simultaneous proof')
    require(not {'hs_sections','hs_shift_plane','hs_shift_site','hs_perp_motion','hs_alt_order',
                 'hs_alt_sections','hs_perp_exists','hs_col_joint','hs_rectangle_of'} & mixed,
            'the simultaneous argument assumed an external comparison or old motion')
    print(len(mixed),'local declarations on the mixed corner route. No second predicate in that trace.')
    early_focus = {m for m in files if m.startswith('SignedFocus')} - {'SignedFocusReport','SignedFocusReturn'}
    early_focus.update({'SignedUnitTrial','SignedUnitBound','SignedUnitDepth','SignedBeforeBound'})
    for module in forward | exchange | ray | shift | col | early_alt | early_focus | {'SignedAltRectangle'}:
        require(not re.search(r'\b(?:rw_marked|rw_at|rax_solution|edgeReturn|IntrinsicSum|'
                              r'ap_value|am_\w+|ag_\w+|wa|ac_compact|ac_partner)\b',
                              files[module]), module + ' uses a recovered chart or arithmetic')
    require(not any(m.startswith('SignedField') for m in reachable(table,'SignedFrameInput')),
            'a comparison model has entered the general frame proof')
    # The local comparison models and schedule cannot supply the axis lemma.
    require(reachable(table,'SignedStartAxis') & set(files) ==
            (forward - {'SignedFrameShift','SignedRootRead','SignedRootCorner'}) | {'SignedStartAxis'},
            'unexpected local dependency in the start argument')
    require('SignedHeatFailures' not in reachable(table,'SignedRevisitReturn'),
            'a separation example entered the return argument')
    require(reachable(table,'SignedPathClosure') & set(files) ==
            {'SignedPathClosure','SignedPathMotion','SignedLiteralPath'},
            'the path criterion must precede the signed geometry and comparison models')
    require(reachable(table,'SignedPathOrder') & set(files) ==
            {'SignedPathOrder','SignedPathCayley','SignedPathClosure','SignedPathMotion','SignedLiteralPath'},
            'local order recovery should be independent of the geometry report')
    require('ReturnSquareCayley' not in reachable(table,'SignedPathOrder'),
            'the order proof should use the earlier axial Cayley lemma')
    require(reachable(table,'SignedPathPoints') & set(files) ==
            (reachable(table,'SignedPathClosure') & set(files)) |
            {'SignedPathPoints','SignedPathMirror','SignedLiteralPoints'},
            'the column proof cannot depend on Cayley order recovery, the report, or examples')
    for name in ('SignedPathCayley', 'SignedPathOrder'):
        code = re.sub(r'/\-.*?\-/','',files[name],flags=re.S)
        require(not re.search(r'\b(?:Temperature|Response|script_sign_polar|hs_path_return|'
                              r'hs_axis_closure|ordered_products|rax_solution|hs_dual)\b', code),
                name + ' uses a global recovery condition')
    prior = prior_names(set.union(*uses.values()))
    require(not set(prior).intersection(local),'collision with historical entry')
    summary = ['module\tproject_modules\ttoolchain_roots\tclosure_sha256']
    symbols = ['consumer\tidentifier\tsource_module\tkind']
    for module, names in uses.items():
        seen = reachable(table,module)
        external = sorted(seen - set(table))
        included = sorted(seen.intersection(table))
        signature = sha('\n'.join(n+'\t'+table[n][0]+'\t'+table[n][1] for n in included).encode())
        summary.append('\t'.join([module,str(len(included)),' '.join(external),signature]))
        for name in sorted(names):
            if name in local:
                require(local[name][0] in seen,(module,name,'import'))
                continue
            candidates = [(f,m,k) for f,m,k in prior.get(name,[]) if m in seen]
            if module.startswith('SignedOrbit') and name in {'Covers','aligned','origin'}:
                prefix = {'Covers':'State','aligned':'LineMotion','origin':'Bridge'}[name]
                code = re.sub(r'/\-.*?\-/','',files[module],flags=re.S)
                require(prefix+'.'+name in code and
                        not re.search(r'(?<!'+prefix+r'\.)\b'+name+r'\b',code), (module,name))
                candidates = [c for c in candidates if c[0].endswith('.'+prefix+'.'+name)]
            if module == 'SignedPathCayley' and len(candidates) > 1:
                code = re.sub(r'/\-.*?\-/','',files[module],flags=re.S)
                suffix = {'left_dist':'Spine', 'cancel_right':'Spine', 'not_two':'Spine',
                          'plus_zero':'PencilMoves', 'projective_plus':'Seed.Incidence'}[name]
                require(suffix+'.'+name in code and
                        not re.search(r'(?<!'+re.escape(suffix)+r'\.)\b'+name+r'\b',code),name)
                candidates = [c for c in candidates if c[0].endswith('.'+suffix+'.'+name)]
            if module.startswith('SignedExact') and name in {'Step','Seen'}:
                code = re.sub(r'/\-.*?\-/','',files[module],flags=re.S)
                require(not re.search(r'(?<!Growth\.)\b'+name+r'\b',code),module)
                candidates = [c for c in candidates if c[0].endswith('.Growth.'+name)]
            if name == 'Response':
                code = re.sub(r'/\-.*?\-/','',files[module],flags=re.S)
                require('Temperature.Response' in code and
                        not re.search(r'(?<!Temperature\.)\bResponse\b',code),module)
                candidates = [c for c in candidates if c[0].endswith('.State.Temperature.Response')]
            if name == 'Same':
                # A second Same exists in the field model. Resolve only the explicit import.
                require(re.search(r'^open (?:Concise\.)?NativeIncidencePlane \(Origin Radial Same\)$',
                                  files[module], re.M),module)
                candidates = [c for c in candidates if c[0] == 'Concise.NativeIncidencePlane.Same']
            if module.startswith('SignedField') and name in {'neg_zero','one_ne_zero','mul_zero','neg_unique'}:
                # Restrict the ledger entry only for an explicitly qualified use.
                require('Fld.' + name in files[module] and
                        not re.search(r'(?<!Fld\.)\b' + name + r'\b', files[module]), name)
                candidates = [c for c in candidates if c[0] == 'Concise.ClaudeModel.Fld.' + name]
            if module.startswith('SignedField') and name in {'norm_ne','mul_cancel','mul_ne'}:
                require('ClaudeModel.' + name in files[module], name)
                candidates = [c for c in candidates if c[0] == 'Concise.ClaudeModel.' + name]
            require(len(candidates)==1,(module,name,candidates,prior.get(name,[])))
            full, owner, kind = candidates[0]
            symbols.append('\t'.join([module,full,owner,kind]))
    print(counts, 'pending in the full module context. This source check does not invoke Lean.')
    print(len(set.union(*uses.values()) - set(local)), 'distinct earlier names checked against the ledger.')
    print(len(table),'project modules via source imports. Toolchain boundaries',sorted(reachable(table,TOP)-set(table)))
    return {'history.tsv':crosswalk(local), 'inventory.tsv':rows, 'imports.tsv':'\n'.join(summary)+'\n', 'uses.tsv':'\n'.join(symbols)+'\n'}

if __name__=='__main__':
    require(sys.argv[1:] in ([],['--refresh']),'expected --refresh or no option')
    for name, text in check().items():
        file = HERE / name
        if sys.argv[1:]:
            file.write_text(text)
        require(file.read_text()==text, name+' is stale')
