"""Validate saved coverage and render the actual elaborated statements."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
report = json.loads((root / 'joint-audit.json').read_text())

def require(valid, label):
    if not valid:
        raise ValueError(label)

require(not report['imports'] and not report['trust'], "kernel configuration")
require(report['checked'] == len(report['terms']) + report['generated'], "kernel size")
require(len(set(report['terms'])) == len(report['terms']), "duplicate dependency")
require(not set(report['excluded']).intersection(report['owners']), "forbidden module")
require(not any(s.startswith(('Mathlib', 'Drk', 'sorryAx')) for s in report['owners'] + report['terms']), "blocked dependency")
require(report['control_rejected'] and len(report['memberships']) == 2, "kernel control and memberships")
rows = report['rows']
traces = {t['root']: t for t in report['traces']}
require(len(rows) == report['declarations'] == len(traces), "declaration size")
require({t['name'] for t in rows} == set(traces), "trace mismatch")
require(not any(t['axioms'] for t in rows), "axiom dependency")
require(sum(t['is_theorem'] for t in rows) == report['theorems'] == 1426, "theorem coverage")

ray_roots = {t['name'] for t in rows if t['is_theorem'] and t['module'].startswith("Ray") and t['module'] != 'RayModels'}
require(len(ray_roots) == 59 and ray_roots.issubset(report['ray_core']), "ray core coverage")
require(not any('Concise.FieldModel.' in s or 'Concise.ClaudeModel.' in s for s in report['ray_core']), "ray core uses field model")
require(set(report['ray_core']).issubset(report['terms']), "ray core outside replay")

approx = set(report['approximation'])
require(approx.issubset(report['terms']), "approximation outside replay")
require('Concise.FieldModel.SectionBalance.approach_return' in approx, "missing approximation root")
require(len(approx)==traces['Concise.FieldModel.SectionBalance.approach_return']['size'], "approximation size")
require(not set(('propext', 'Quot.sound', 'Classical.choice', 'sorryAx')).intersection(report['terms']), "axiom name")
require(sum(t['is_theorem'] for t in rows if t['module'].startswith('Balance')) == 96, "projection coverage")
require(len([s for s in report['sources'] if s.startswith('Balance') and s.endswith('.lean')]) == 22, "projection modules")
streams = {f for f in report['sources'] if f.startswith('Stream') and f.endswith('.lean')}
require(len(streams) == 22, "stream modules")
require(sum(t['is_theorem'] for t in rows if t['module']+'.lean' in streams) == 98, "stream statements")
for kind, root_name, required in (
    ('turn', 'common_turn', ['transport_columns','skew_columns','tail_columns','tail_isometry','tail_inverse']),
    ('test', 'thermal_selection', ['read_maps','paired_iff','thermal_pole','visible_cap','pole_ceiling'])
):
    terms = set(report[kind])
    full = 'Concise.FieldModel.SectionLimit.' + root_name
    require(terms.issubset(report['terms']) and full in terms, kind + " coverage")
    require(len(terms) == traces[full]['size'], kind + " size")
    for name in required:
        require('Concise.FieldModel.SectionLimit.'+name in terms, kind+" missing "+name)
    require(not any(s.endswith(('.growth_without_descent','.phase_with_zero_divisors',
                                '.column_descent','.descent_without_pole_continuity')) for s in terms), kind + " example")
native = {t['name'] for t in rows if t['is_theorem'] and t['module'] in ('GlueNative','GlueHistory')}
core = set(report['history_core'])
require(len(native) == 14 and native.issubset(core), "native shared point coverage")
require(core.issubset(report['terms']), "native shared points outside replay")
require(not any('Concise.FieldModel.' in s or 'Concise.ClaudeModel.' in s for s in core), "field dependency in shared points")
rigid = set(report['rigidity_core'])
require(rigid.issubset(report['terms']), "rigidity outside replay")
for name in ('full_transport','recurrent_fixed','invariant_unique','stage_two_iff',
             'triangle_rigidity','one_resolution','visible_twins','orbit_pair','nested_pole'):
    require('Concise.FieldModel.SectionGlue.' + name in rigid, "untraced rigidity statement " + name)
require(not any(s.endswith(('.JointTail','.Reproducing','.thermal_selection','.bounded_six',
                            '.recurrent_iff_reply','.individual_without_reuse','.ordered_recurrence',
                            '.recurrence_without_descent')) for s in rigid), 'model or stream used in rigidity')
glue_rows = [t for t in rows if t['module'].startswith('Glue') and t['is_theorem']]
require(len(glue_rows) == 101, 'local selection statements')
require(len({t['module'] for t in glue_rows}) == 21, 'local selection modules')
for model_name in ('individual_without_reuse','ordered_recurrence','recurrence_without_descent'):
    witness, = [t for t in glue_rows if t['name'].endswith('.'+model_name)]
    require('∀ {F : Type}' not in witness['type'] and '∀ (F : Type)' not in witness['type'], 'model field input')
helpers=set(report['generated_proofs'])
index = {}
for file, digest in report['sources'].items():
    data = (root / file).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, "changed source " + file)
    if not file.endswith('.lean'):
        continue
    m = Path(file).stem
    locations = {}
    for n, line in enumerate(data.decode().splitlines(), 1):
        hit = re.match(r'^(theorem|def) (\w+)', line)
        if hit:
            locations[hit[2]] = (n, hit[1])
    index[m] = locations
require(len(index) == 404, "module coverage")
require(set(index) == {t['module'] for t in rows}, "ownership")
for m, loc in index.items():
    owned = [t for t in rows if t['module'] == m]
    declared = {t['name'].split('.')[-1] for t in owned if t['is_theorem'] and t['name'] not in helpers}
    require(declared == {s for s, (_, k) in loc.items() if k == 'theorem'}, m + ' proofs')
    for k in loc:
        require(any(t['name'].endswith('.' + k) for t in owned), m + '.' + k)

require(sum(k == 'def' for m in index for _, k in index[m].values()) == 95, "definition count")
require({name for m in index if m.startswith('Stream') for name, (_, k) in index[m].items() if k == 'def'} ==
        {'JointTail','NearSq','PlaneTail'}, "stream definitions")
require({name for m in index if m.startswith('Glue') for name, (_, k) in index[m].items() if k == 'def'} ==
        {'route','Candidate','Update','Reuse','Recurrent'}, "new definition inventory")
frame_rows = [t for t in rows if t['module'].startswith('Frame') and t['is_theorem']]
require(len(frame_rows) == 140 and len({t['module'] for t in frame_rows})==36, 'frame coverage')
require({name for m in index if m.startswith('Frame') for name, (_, k) in index[m].items() if k == 'def'} ==
        {'RowSpan','Generated'}, "frame definitions")
native_frame = {t['name'] for t in frame_rows if t['name'].startswith('Concise.NativeIncidenceDiagram.')}
free=set(report['frame_core'])
require(len(native_frame)==62 and native_frame.issubset(free), 'native frame statements')
require(free.issubset(report['terms']), 'native frame closure')
require(not any('Concise.FieldModel.' in s or 'Concise.ClaudeModel.' in s for s in free), "field dependency in frame")
for key, wanted, forbidden in (
    ('marked_core',['marked_chart','align_laws','intrinsic_length_one','mark_expansion','scalar_readback','pairing_readback'],
     ['Generated','generated_basis','shared_event','return_balance']),
    ('generator_core',['generated_basis','recover_gram','return_balance','shifted_line','balanced_rows','zero_row','mark_anchor'],
     ['marked_chart','mark_expansion','axis_bridge'])):
    terms=set(report[key])
    require(terms.issubset(report['terms']),key+' outside replay')
    for name in wanted:
        require('Concise.FieldModel.EventFrame.'+name in terms, key+' missing '+name)
    for name in forbidden:
        require('Concise.FieldModel.EventFrame.'+name not in terms, key+' unexpected '+name)
    require(not any(s.endswith(('.Reproducing','.Reuse','.Recurrent','.frame_centre','.constructed_event','.twist_event'))
                    for s in terms), key+' example or selection dependency')
for name in ('twist_event','constructed_event'):
    witness, = [t for t in frame_rows if t['name'].endswith('.'+name)]
    require('∀ {F : Type}' not in witness['type'] and '∀ (F : Type)' not in witness['type'], 'external model input')
row_roots = [t for t in rows if t['module'].startswith('Rows') and t['is_theorem']]
require(len(row_roots)==126 and len({t['module'] for t in row_roots})==37, "row coverage")
require({name for m in index if m.startswith('Rows') for name, (_, k) in index[m].items() if k=='def'} ==
        {'Intercept','Rebuild','AreaDual','rows_graph_axis','rows_graph_plane'}, "row definition inventory")
native_rows = {t['name'] for t in row_roots if t['name'].startswith('Concise.NativeIncidenceDiagram.')}
free=set(report['row_core'])
require(len(native_rows)==92 and native_rows.issubset(free), "native row statements")
require(free.issubset(report['terms']), 'native row closure')
require(not any('Concise.FieldModel.' in s or 'Concise.ClaudeModel.' in s for s in free), 'field dependency in native rows')
for key, root_name, expected in (
    ('row_test_core','rows_datum',
     ('rows_joint','rows_two_signs','rows_axes','rows_pole','rows_local_expansion','rows_area_commutes',
      'rows_rebuild_contact','rows_rebuild_iff','rows_turn_spatial_iff','rows_cut_positive')),
    ('internal_core','rows_internal',
     ('rows_assemble','rows_field_laws','rows_cut_add','rows_cut_inv','rows_cut_times','rows_span_total','rows_divide')),
    ('operators_core','rows_dual_operators',
     ('rows_graph_phase','rows_field_laws','rows_assemble','rows_joint','products_iff','four_products','central_operator',
      'compact_skew','compact_self_minus','boost_self','boost_skew_minus'))):
    terms=set(report[key])
    root_name_full, = [t['name'] for t in row_roots if t['name'].endswith('.'+root_name)]
    require(root_name_full in terms and len(terms)==traces[root_name_full]['size'],key+' trace')
    require(terms.issubset(report['terms']),key+' outside replay')
    for name in expected:
        require(any(n.endswith('.'+name) for n in terms),key+' missing '+name)
    require(not any(n.endswith(('.rows_model_cut','.rows_split','.twist_event','.constructed_event',
                                '.model_span','.model_frame')) for n in terms),key+' model input')
require(set(report['row_test_core']).issubset(free),'joint outside native closure')
for name in ('rows_split',):
    witness, = [t for t in row_roots if t['name'].endswith('.'+name)]
    require('∀ {F : Type}' not in witness['type'] and '∀ (F : Type)' not in witness['type'], 'external field premise')
polar = [t for t in rows if t['module'].startswith('Polar') and t['is_theorem']]
require(len(polar)==132 and len({t['module'] for t in polar})==39,"polar proof coverage")
require({name for m in index if m.startswith('Polar') for name,(_,k) in index[m].items() if k=='def'} ==
        set(["polar_code_add","polar_code_bind","polar_code_carrier","polar_code_cut","polar_code_eq","polar_code_gate","polar_code_gram","polar_code_inv","polar_code_mul","polar_code_neg","polar_code_of","polar_code_one","polar_code_star","polar_code_zero","polar_hom_exchange","polar_lift_rule","polar_spectral_laws","polar_spectral_project"]), "polar definition inventory")
require(len(helpers)==5 and {s.split('.')[-2] for s in helpers}==
        {'polar_code_'+n for n in ('of','bind','cut','one','zero')}, 'generated proof inventory')
native = {t['name'] for t in polar if t['name'].startswith('Concise.NativeIncidenceDiagram.')}
require(len(native)==88 and helpers<=native, "native polar inventory")
free = set(report['polar_core'])
require(native<=free<=set(report['terms']), "native polar closure")
require(not any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in free),
        "external field in native polar closure")
require(not {'propext','Classical.choice','Quot.sound','sorryAx'}.intersection(report['terms']),
        'standard axiom or placeholder')
for key, roots, expected in (
    ('code_core', ('polar_code_laws','polar_code_table'),
      ('polar_code_mul_read','polar_code_inv_read','polar_code_star_read','polar_code_dec',
       'polar_code_gate_read','polar_code_inv_zero','rows_span_total')),
    ('polar_dual_core', ('polar_code_dual','polar_code_forced'),
      ('polar_code_laws','polar_code_read','polar_code_terms','polar_code_neg_neg',
       'polar_code_neg_add','polar_code_star_neg','polar_code_mul_neg')),
    ('pair_core', ('polar_thermal_iff',),
      ('polar_thermal_skew','polar_thermal_pair','polar_thermal_shift','polar_thermal_triangle',
       'polar_thermal_legs_inv','polar_thermal_leg','polar_thermal_make','polar_thermal_flip')),
    ('lift_core', ('polar_lift_iff',),
      ('polar_lift_all','polar_half_iff','polar_mirror_iff','polar_transport','polar_exchange_form'))):
    names = set(report[key])
    require(names<=set(report['terms']), key+' outside replay')
    if key != 'lift_core':
        require(names<=free, key+' outside native closure')
    for short in roots+expected:
        require(any(n.endswith('.'+short) for n in names), key+' missing '+short)
    if len(roots)==1:
        full, = [n for n in names if n.endswith('.'+roots[0])]
        require(len(names)==traces[full]['size'],key+' trace mismatch')
for name in ('polar_model_total','polar_model_gap','polar_hom_twist'):
    witness, = [t for t in polar if t['name'].endswith('.'+name)]
    require(not witness['type'].strip().startswith('∀'), name+' universal premise')
for name in ('polar_code_laws','polar_code_table','polar_code_dual','polar_code_forced',
             'polar_thermal_iff','polar_thermal_direction','polar_spectral_fixed_iff'):
    decl, = [t for t in polar if t['name'].endswith('.'+name)]
    require('ReturnsAt' in decl['type'] and 'Fld ' not in decl['type'],name+' marked return interface')
matcher = {t['name'] for t in rows if not t['is_theorem'] and
           t['name'].split('.')[-1] not in index[t['module']]}
require(len(matcher)==17 and sum(name.endswith(".joint_hull_coverage.match_1_1") for name in matcher)==1 and sum(name.endswith(".ordered_sites.match_1_1") for name in matcher)==1 and all('.match_' in name for name in matcher), 'generated match definitions')
require(len(rows)==sum(map(len,index.values()))+len(matcher)+len(helpers), 'rendered coverage')
ordered = [t for t in rows if t['module'].startswith('Ordered') and t['is_theorem']]
require(len(ordered)==116 and {m for m in index if m.startswith('Ordered')}==
        set(["OrderedBase","OrderedCongr","OrderedLinear","OrderedWords","OrderedMark","OrderedProbe","OrderedPhase","OrderedPhaseRatio","OrderedProducts","OrderedPowers","OrderedComplex","OrderedCentre","OrderedSteps","OrderedSites","OrderedGrowth","OrderedChord","OrderedReverse","OrderedCycleBuild","OrderedCycle","OrderedSplitRead","OrderedSplitParts","OrderedSplitOps","OrderedSplitLaws","OrderedSplitRoots","OrderedHeatRatio","OrderedHeatPoint","OrderedHeat","OrderedHeatSigns","OrderedSelection","OrderedModels","OrderedGeometryPoint","OrderedGeometryMetrics","OrderedGeometryPole","OrderedGeometryPhase","OrderedGeometryImage","OrderedGeometryDouble","OrderedGeometryReturn","OrderedEntry"]), 'ordered proof coverage')
require({name for m in index if m.startswith('Ordered') for name,(_,k) in index[m].items() if k=='def'} ==
        set(["ordered_phase","ordered_h","ordered_scale","ordered_eq2","ordered_eq3","ordered_boost","ordered_compact","ordered_act","ordered_products","ordered_grows","ordered_cycle","ordered_split_trace","ordered_split_pair","ordered_geometry_point","ordered_geometry_action","ordered_delta","ordered_geometry_image","ordered_split_coordinates","ordered_probe"]), 'ordered definition inventory')
ordered_native = {t['name'] for t in ordered if t['module']!='OrderedModels'
                  and not t['name'].endswith('.ordered_exists')}
free = set(report['ordered_core'])
require(len(ordered_native)==111 and ordered_native<=free<=set(report['terms']), 'native ordered coverage')
require(not any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in free),
        'field model dependency in ordered proofs')
for key, roots, expected in (
    ('cycle_core', ('ordered_cycle_iff',), ('ordered_cycle_build','ordered_cycle_extract',
        'ordered_delta_reverse','ordered_chord','ordered_delta_move')),
    ('reproduction_core', ('ordered_reproduction',), ('ordered_cycle_iff','ordered_phase_iff',
        'ordered_geometry_from_zero','ordered_geometry_double_pole','ordered_all_words')),
    ('complex_core', ('ordered_complex_iff','ordered_split_laws','ordered_split_fixed'),
        ('ordered_split_roots','ordered_expansion','ordered_grows_steps','ordered_split_unique')),
    ('heat_core', ('ordered_thermal_iff',), ('ordered_heat_axis','ordered_heat_signs',
        'ordered_expansion','polar_thermal_phase')),
    ('witness_core', ('ordered_exists',), ('ordered_model_total','ordered_complex_iff','ordered_words'))):
    names = set(report[key])
    require(names<=set(report['terms']), key+' outside replay')
    if key != 'witness_core':
        require(names<=free, key+' outside native closure')
    for short in roots+expected:
        require(any(n.endswith('.'+short) for n in names), key+' missing '+short)
    if len(roots)==1:
        full, = [n for n in names if n.endswith('.'+roots[0])]
        require(len(names)==traces[full]['size'],key+' trace mismatch')
for name in ('ordered_exists','ordered_model_total','ordered_model_gap','ordered_model_obstruction'):
    witness, = [t for t in ordered if t['name'].endswith('.'+name)]
    require(witness['type'].strip().startswith('∃'),name+' closed existence')
for name in ('ordered_reproduction','ordered_cycle_iff','ordered_thermal_iff',
             'ordered_complex_iff','ordered_skew','ordered_J','ordered_split_laws'):
    decl, = [t for t in ordered if t['name'].endswith('.'+name)]
    require('ReturnsAt' in decl['type'] and 'Fld ' not in decl['type'],name+' marked return interface')
positive = [t for t in rows if t['module'].startswith('Positive') and t['is_theorem']]
require(len(positive)==114 and {m for m in index if m.startswith('Positive')} ==
        set(["PositiveBase","PositiveStep","PositiveHeat","PositiveFresh","PositiveBalance","PositiveSampleMove","PositiveSampleDifference","PositiveSample","PositivePoint","PositiveFour","PositiveOpposite","PositiveBound","PositiveSkew","PositiveNodes","PositiveLarge","PositiveBlock","PositiveDilute","PositiveConstruct","PositiveJoint","PositiveExit","PositiveWeights","PositiveExpansion","PositiveModelCells","PositiveReal","PositiveModel","PositiveAreaMoments","PositiveAreaDet","PositiveArea","PositiveExamples","PositiveCarry","PositiveCoverage","PositiveRegionSample","PositiveRegionFlag","PositiveRegion","PositiveForms","PositiveEntry"]), 'positive proof coverage')
require({name for m in index if m.startswith('Positive') for name,(_,k) in index[m].items() if k=='def'} ==
        set(["positive_ladder","positive_balance","positive_expand","positive_area_det","positive_joint","positive_area_reading","positive_area_gram","positive_mix","positive_return","positive_four"]), 'positive definition inventory')
positive_native = {t['name'] for t in positive if '.State.Positive.' in t['name']}
free = set(report['positive_core'])
require(len(positive_native)==81 and positive_native<=free<=set(report['terms']), 'native positive coverage')
require(not any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in free),
        'field model dependency in positive proofs')
for key, root_name, expected in (
    ('four_core','positive_four_iff', ('positive_asymmetric','positive_construct',
        'positive_cell_sample','positive_dilute','positive_large')),
    ('ladder_core','positive_heat_iff', ('positive_step','positive_heat_image')),
    ('expand_core','positive_expand_iff', ('positive_exit','positive_fresh_after','positive_step')),
    ('solution_core','positive_solution', ('positive_coverage_iff','positive_expand_iff',
        'positive_four_iff','positive_ladder_iff','ordered_thermal_iff')),
    ('forms_core','positive_forms_adjoints', ('polar_code_dual','ordered_boost','ordered_compact')),
    ('angular_core','positive_area_reproduction', ('positive_area_factor','positive_area_formula',
        'positive_area_nodes','positive_area_live'))):
    names = set(report[key])
    require(names<=set(report['terms']),key+' outside replay')
    if key!='angular_core':
        require(names<=free, key+' outside native closure')
    for short in expected:
        require(any(n.endswith('.'+short) for n in names), key+' missing '+short)
    full, = [n for n in names if n.endswith('.'+root_name)]
    require(len(names)==traces[full]['size'],key+' trace mismatch')
for name in ('positive_example_real','positive_example_twist','positive_example_gap','positive_example_complex'):
    witness, = [t for t in positive if t['name'].endswith('.'+name)]
    require(witness['type'].strip().startswith('∃'),name+' closed existence')
for name in ('positive_reproduction','positive_expand_iff','positive_depth','positive_forms_adjoints',
             'positive_four_iff','positive_solution','positive_selection','positive_phase','positive_extend'):
    decl, = [t for t in positive if t['name'].endswith('.'+name)]
    require('ReturnsAt' in decl['type'] and 'Fld ' not in decl['type'],name+' marked return interface')

signs = [t for t in rows if t['module'].startswith('ScriptSign') and t['is_theorem']]
require(len(signs)==92 and {m for m in index if m.startswith('ScriptSign')} ==
        set(["ScriptSignNear","ScriptSignInterval","ScriptSignStream","ScriptSignGraph","ScriptSignAlgebra","ScriptSignArrive","ScriptSignCoverFlag","ScriptSignCover","ScriptSignConverse","ScriptSignPolar","ScriptSignPair","ScriptSignLink","ScriptSignDouble","ScriptSignSites","ScriptSignFilter","ScriptSignGrowth","ScriptSignQuadraticShift","ScriptSignQuadraticMonic","ScriptSignQuadratic","ScriptSignReturn","ScriptSignImages","ScriptSignHistory","ScriptSignModels","ScriptSignLaw","ScriptSignEntry"]), 'sign proof coverage')
require({name for m in index if m.startswith('ScriptSign') for name,(_,k) in index[m].items() if k=='def'} ==
        set(["script_sign_interval","script_sign_history","script_sign_index","script_sign_window","script_sign_sample","script_sign_growth"]), 'sign definition inventory')
sign_native = {t['name'] for t in signs if '.State.ScriptSign.' in t['name']}
free = set(report['sign_core'])
require(len(sign_native)==88 and sign_native<=free<=set(report['terms']), 'native sign coverage')
require(not any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in free),
        'field model dependency in sign proofs')
for name, expected in (
    ('graph', ('interval','middle','near','stream','modulus')),
    ('coverage', ('arrive','graph','edge','project','norm','fourth')),
    ('squares_iff', ('from_squares','all_squares','polar','unit_root','fixed_root')),
    ('history_iff', ('enlarge','one_iff','all_squares','from_squares')),
    ('enlarge', ('filter','escape','fresh','double','determine','leg','image')),
    ('split', ('history_iff','quadratic_general','quadratic_shift','quadratic_vieta')),
    ('unmarked', ('history_iff','whole','some','growth_iff')),
    ('entry', ('coverage','joint','law','growth_iff','heat','all_squares'))):
    key = name+'_sign_core'
    names = set(report[key])
    require(names<=free, key+' outside native closure')
    for short in expected:
        require(any(n.endswith('.script_sign_'+short) for n in names), key+' missing '+short)
    full, = [n for n in names if n.endswith('.script_sign_'+name)]
    require(len(names)==traces[full]['size'],key+' trace mismatch')
    require(not any(n.endswith(('.Range.Unique','.unique_search','.unique_markov',
                  '.positive_region_coverage','.positive_script')) for n in names),
            key+' depends on radial uniqueness route')
for name in ('model','real','twist','gap'):
    witness, = [t for t in signs if t['name'].endswith('.script_sign_'+name)]
    require(witness['type'].strip().startswith('∃'),name+' closed existence')
for name in ('entry','law','coverage','all','joint','heat','expand','norm_root'):
    decl, = [t for t in signs if t['name'].endswith('.script_sign_'+name)]
    require('Law' in decl['type'] and 'Unique' not in decl['type'] and 'Fld ' not in decl['type'],
            name+' script interface')
for name in ('unmarked','split','invariant','some','solution','squares_iff','reproduction'):
    decl, = [t for t in signs if t['name'].endswith('.script_sign_'+name)]
    require('Repeat.Law' not in decl['type'] and 'Unique' not in decl['type'] and 'Fld ' not in decl['type'],
            name+' independent interface')


# The three concrete existence and separation theorems are checked as part
# of the full replay. Each remaining joint proof is also checked in a closure
# excluding the model namespaces.
joint = {t['name'].rsplit('.',1)[1]:t for t in rows if t['module'].startswith('Joint') and t['name'] not in matcher}
require(len(joint)==106 and len({t['module'] for t in joint.values()})==33, 'joint declaration coverage')
require({n for n,t in joint.items() if t['kind']=='definition'}==set(["joint_positive","joint_negative","joint_read","joint_tests","joint_generator","joint_trace","joint_sum","joint_bound"]), 'joint definition inventory')
jproofs = {n:t for n,t in joint.items() if t['is_theorem']}
models = {'joint_degree_independent','joint_exists','joint_closure_gap'}
require(len(jproofs)==98 and all(jproofs[n]['type'].strip().startswith('∃') for n in models), 'joint examples')
jfree = set(report['joint_core'])
require({t['name'] for n,t in jproofs.items() if n not in models} <= jfree <= set(report['terms']), 'joint native split')
require(not any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in jfree), 'joint field model')
require(not any(jproofs[n]['name'] in jfree for n in models), 'joint example leakage')
targets = {
    "classify": "force pin spatial_block all_pairs",
    "linear": "classify generator_linear",
    "recover": "trace_phase phase classify",
    "cycle": "recover trace_build",
    "degree_thermal": "degree_balance_iff degree_share degree_iff degree_select degree_even",
    "threshold": "linear_decay square_decay cap_three agree_index",
    "threshold_all": "linear_decay square_decay cap_three restrict",
    "closure_dual": "closure_history",
    "closure_ceiling": "closure_grid closure_temperature closure_root",
    "hull_search": "hull_unique hull_fixed hull_coverage",
    "selection": "threshold closure_temperature",
    "pair_iff": "cycle closure_ceiling",
    "represent": "hull_history hull_row hull_back",
    "entry": "recover pair_iff represent selection"
}
for name,dep in targets.items():
    row=jproofs['joint_'+name]
    terms=set(report[name+'_joint_core'])
    require(terms<=jfree and row['name'] in terms and len(terms)==traces[row['name']]['size'], 'trace '+name)
    for sub in dep.split():
        require(joint['joint_'+sub]['name'] in terms, name+' missing '+sub)
    if name in ('threshold','threshold_all','selection','entry','pair_iff','classify','linear','recover','represent'):
        require(not any(n.endswith(('.Repeat.Law','.Range.Unique','.Flow.ClosedTable','.unique_markov')) for n in terms),
                'extra closure dependency '+name)
for n in ('joint_selection','joint_entry','joint_threshold','joint_threshold_all','joint_bound'):
    ty=joint[n]['type']
    require(not any(t in ty for t in ('Repeat.Law','Range.Unique','Flow.ClosedTable','Fld ','AtIndex','Projective.exponent')),n+' extra input')
require('joint_bound' in jproofs['joint_threshold']['type'] and 'Decays' in jproofs['joint_threshold']['type'], 'missing thermal comparisons')
require('joint_trace' in jproofs['joint_cycle']['type'] and 'ordered_cycle' in jproofs['joint_cycle']['type'], 'cycle interface')
require('joint_tests' in jproofs['joint_classify']['type'] and 'joint_generator' in jproofs['joint_classify']['type'], 'adjoints interface')

out = [
    '# Checked statements for the two adjoint tests and thermal selection of cubic return', '',
    'The statements below come from the elaborated Lean declarations. A theorem can have hypotheses even when its axiom list is empty.',
    '',
    f"The combined replay covers {report['theorems']-len(helpers):,} named theorems, {len(helpers)} generated proofs and 95 explicit definitions. Together with {len(matcher)} generated match definitions these account for all {report['declarations']:,} local declarations. It checked {report['proofs']:,} proofs in {report['checked']:,} declarations with zero imported modules in the replay environment and trust level zero.",
    '',
    'The local dependencies listed for each statement are transitive. The [full audit](joint-audit.json) includes the dependency terms, source hashes and generated helpers.',
    '', '[Generated proofs](#generated-proofs) · [Generated match definitions](#generated-match-definitions)', '',
    '## Modules', '',
    '| Module | Theorems | Definitions |', '|---|---:|---:|'
]
for m, loc in index.items():
    proofs = sum(k == 'theorem' for _, k in loc.values())
    out.append(f'| [{m}](#{m.lower()}) | {proofs} | {len(loc)-proofs} |')
for m, loc in index.items():
    out += ['', f'## {m}', '']
    for name, (line, kind) in loc.items():
        r, = [t for t in rows if t['module'] == m and t['name'].endswith('.' + name)]
        trace = traces[r['name']]
        out += [f"### [{name}]({m}.lean#L{line})", '',
                f"Lean {kind} · axioms `{r['axioms']}` · {trace['size']:,} declarations in closure.",
                '', '```lean', r['type'], '```', '']
        deps = [t.rsplit('.',1)[-1] for t in trace['local']]
        if deps:
            out += ['Local dependencies include ' + ', '.join(f'`{d}`' for d in sorted(deps)) + '.', '']
for heading, names in [('Generated proofs', helpers),('Generated match definitions', matcher)]:
    out += ['', '## '+heading, '']
    for t in rows:
        if t['name'] not in names:
            continue
        trace = traces[t['name']]
        out += ['### '+'.'.join(t['name'].split('.')[-2:]), '',
                f"Module `{t['module']}` · axioms `{t['axioms']}` · {trace['size']:,} declarations in closure.",
                '', '```lean', t['type'], '```','']
(root / 'joint-propositions.md').write_text('\n'.join(out))
print("Verified and rendered", report['theorems']-len(helpers), "named theorems,", len(helpers), "generated proofs and", sum(len(loc) for loc in index.values())-report['theorems']+len(helpers), "definitions plus", len(matcher), "generated match definitions.")
