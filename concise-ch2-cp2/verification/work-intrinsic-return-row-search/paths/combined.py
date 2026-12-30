"""Reconcile the prior proof ledger with the standalone Lean receipt.
This checker operates on saved evidence. It never requests a compiler run.
"""
import csv
import re
import sys
from audit import HERE, SEARCH, ledger, require, signed as source_check
from selection import closure, NS, INPUT
import verify_bridge

SIGNED = SEARCH / 'signed'

def datum_rows(prior, args, result):
    """Trace the return sentence inside the two checks over every replayed theorem."""
    total,_,recorded,both,_,_,delta,_ = result
    db = {**prior, **{n:('standalone',k,'',d) for n,k,d in delta}}
    require(len(db)==total and recorded==both==len(args)
            and set(args)=={n for n,v in db.items() if v[1]=='theorem'},
            'incomplete datum recording inventory')
    search = set(verify_bridge.replay_inputs.material()[1])
    datum = INPUT+'datum'
    model = NS+'sgl_exists'
    state = NS.removesuffix('Joint.')
    specs = [
        (datum, None),
        (model, []),
        (NS+'hs_constructed_record', []),
        ('Concise.ClaudeModel.row_inj',['Concise.NativeIncidenceDiagram.LocalBook.SameRow']),
        (NS+'hs_input_faces',[NS+'rax_solution']),
        (NS+'au_links',['forall']),
        (NS+'pure_chain_read',[NS+'pure_chain','other']),
        (state+'DistinctAxis', None),
        (NS+'rax_solution', None),
        (NS+'hs_geometry', None),
        (state+'WholeComparison', None),
        (NS+'hs_point_return', None),
        (NS+'hs_rebuild', None),
        (NS+'pure_record', None),
        (NS+'pure_record_read', [NS+'pure_record']),
        (NS+'hs_exact_criterion', []),
        (NS+'hs_exact_fixed_table', []),
        (NS+'hs_exact_admission_point', [state+'WholeComparison']),
        (NS+'hs_exact_joint_selection', [datum]),
        (NS+'hs_exact_geometry', [datum]),
        (NS+'hs_exact_decode', [NS+'rax_solution',state+'DistinctAxis','Or']),
        (NS+'hs_exact_repeat', [NS+'rax_solution','Or']),
        (NS+'hs_exact_units', [NS+'rax_solution',state+'DistinctAxis']),
        (NS+'hs_exact_presentations', [NS+'rax_solution',state+'DistinctAxis']),
        (NS+'hs_exact_equations', [NS+'rax_solution']),
        (NS+'hs_exact_slice_iff', [NS+'hs_exact_exchange','Not']),
        (NS+'sgl_solution', []),
        (NS+'au_alias', []),
        (NS+'hs_exact_readback', [NS+'rax_solution',NS+'pure_chain']),
        (NS+'hs_exact_register', ['other',NS+'rax_solution',NS+'pure_chain']),
        (NS+'hs_exact_profile', [NS+'rax_solution']),
        (NS+'hs_exact_record_strength', []),
        (NS+'hs_exact_recorded_model', []),
        (NS+'hs_exact_common_model', []),
    ]
    uses_model = {model,NS+'au_alias',NS+'hs_exact_recorded_model',NS+'hs_exact_common_model'}
    mentions_datum = uses_model | {datum} | {NS+'hs_exact_'+s for s in
        ('criterion','fixed_table','admission_point','joint_selection','geometry','decode','record_strength','slice_iff')} | {NS+'sgl_solution'}
    rows = [('name','kind','outer_binders','proposition_inputs','closure','mentions_named_datum',
             'uses_existence_proof','search_or_probe_dependencies','recorded_and_read_on_both')]
    for n, heads in specs:
        nodes = closure(db,n)
        require(not (nodes & search), 'proof search entered datum path '+n)
        require((datum in nodes)==(n in mentions_datum), 'named datum dependency changed '+n)
        require((model in nodes)==(n in uses_model), 'existence dependency changed '+n)
        if n in uses_model:
            require(not args[n], 'parameter in closed datum proof '+n)
        if n==model:
            require(not (nodes & {NS+'rax_solution',NS+'pure_record',NS+'hs_geometry',
                                  NS+'hs_constructed_record'}),
                    'existence uses the later recording or paired solution')
        if n==NS+'hs_constructed_record':
            require(not args[n] and not (nodes & {NS+'hs_exact_criterion','Concise.ReturnInput.datum'})
                    and {NS+'hs_geometry',NS+'rax_solution',NS+'hs_constructed_closure',
                         'Concise.ClaudeModel.row_inj'} <= nodes, 'geometry entry changed')
        if heads is None:
            require(db[n][1]=='definition' and n not in args, 'expected definition '+n)
        else:
            require(db[n][1]=='theorem' and [a[2] for a in args[n] if a[1]]==heads,
                    'unexpected datum path input '+n)
        rows.append((n.split('.')[-1] if n!=datum else 'ContactInput.datum', db[n][1],
                     len(args[n]) if heads is not None else '-',
                     ','.join(h.split('.')[-1] for h in heads) if heads else '-',
                     len(nodes),int(datum in nodes),int(model in nodes),len(nodes & search),
                     'yes' if heads is not None else '-'))
    require({NS+'pure_record_read',NS+'hs_exact_criterion'} <= set(db[NS+'hs_exact_record_strength'][3]),
            'missing direct recovery from the record')
    shared = closure(db,model) & closure(db,NS+'hs_constructed_record')
    require(len(shared)==1354 and {'Concise.FieldModel.Euclid.Complex','Concise.ClaudeModel.row_inj'} <= shared,
            'shared witness dependencies changed')
    require({NS+'ac_compact',NS+'ac_partner',NS+'ac_shift',NS+'ac_recip',NS+'am_mul'} <=
            closure(db,NS+'hs_exact_equations'), 'missing scale equation ingredients')
    return rows


def reconcile(db, types, result, sentence=False, fold=False):
    total, extra, registered, both, reached, used_proofs, delta, records = result
    db = dict(db)
    old = set(db)
    old_theorems = set(types)
    args = {n: a for n,(a,_) in types.items()}
    fresh = set()
    for n,kind,deps in delta:
        require(n not in db and kind in ('theorem','definition','inductive','constructor','recursor'), n)
        require(not n.startswith(('Mathlib.', 'Drk.')) and n != 'sorryAx', n)
        require(len(set(deps)) == len(deps), n)
        db[n] = ('standalone',kind,'',deps)
        fresh.add(n)
    require(len(db)==total and all(set(entry[3])<=db.keys() for entry in db.values()),
            'wrong total or unresolved dependency')
    roots = set(verify_bridge.assemble(sentence=sentence,fold=fold)[1])
    classified = set()
    for n,kind,a in records:
        require(n in db and db[n][1]==kind and n not in classified, n)
        classified.add(n)
        if kind=='theorem':
            require(n not in args and n in fresh, n)
            args[n]=a
    require(classified == roots | (fresh & args.keys()), 'wrong binder inventory')
    require(set(args)=={n for n,v in db.items() if v[1]=='theorem'},'incomplete premise audit')
    require(len(args)==registered==both,'incomplete registration or readback')
    groups = {n:closure(db,n) for n in roots}
    used = set().union(*groups.values())
    require(len(used)==reached and len(used & args.keys())==used_proofs,'closure size')
    require(fresh <= used, 'unreachable new constant')
    relation = [[False,'sort',[]], [False,'forall',[]]]
    for name in ('hs_exact_criterion','hs_exact_fixed_table','hs_exact_one_table','hs_exact_record_strength',
                 'hs_exact_scan_datum','hs_exact_rows_identity','hs_exact_exchange_datum','hs_exact_table_iff'):
        n = NS+name
        tail = [[False,'sort',[]]] if name=='hs_exact_record_strength' else []
        require([t[1:] for t in args[n]]==relation+tail,n)
        require(NS+'sgl_exists' not in groups[n], 'arbitrary Q depends on the model')
    for name in ('hs_exact_datum','hs_exact_joint_selection','hs_exact_arithmetic','hs_exact_select','hs_exact_geometry',
                 'hs_exact_separate','hs_exact_expansion','hs_exact_mixed','hs_exact_truth'):
        n=NS+name
        require([t[1:] for t in args[n]]==relation+[[True,INPUT+'datum',[INPUT+'datum']]],n)
        require(NS+'sgl_exists' not in groups[n], 'arbitrary Q depends on the model')
    for name in ('hs_exact_joint_model','hs_exact_geometry_model','hs_exact_common_model',
                 'hs_exact_selected_model','hs_exact_witness','hs_exact_recorded_model','hs_exact_exchange_model'):
        n=NS+name
        require(not args[n] and NS+'sgl_exists' in groups[n],n)
    for name in ('hs_exact_scan_split','hs_exact_live','hs_exact_live_record'):
        n=NS+name
        require([t[1:] for t in args[n]]==relation+[[False,'other',[]]]*2+
                [[True,NS+'hs_exact_scan',[NS+'hs_exact_scan']]],n)
        require(NS+'sgl_exists' not in groups[n], 'scan proof depends on the model')
    for name in ('hs_exact_null','hs_exact_real_separation','hs_exact_skew_separation',
                 'hs_exact_incomparable','hs_exact_rotation_gap','hs_exact_square_gap'):
        n=NS+name
        require(not args[n],n)
    scan = NS+'hs_exact_scan'
    require(groups[scan] == {scan,'And','And.intro','Eq','Eq.refl','Exists','Exists.intro',
                             'False','Iff','Iff.intro','Not','Or','Or.inl','Or.inr'},
            'literal scan vocabulary')
    exchange = NS+'hs_exact_exchange'
    require(groups[exchange] == groups[scan] - {scan} | {exchange}, 'literal exchange vocabulary')
    inputs = relation+[[False,'other',[]]]*2
    for name in ('hs_exact_exchange_iff','hs_exact_exchange_fold'):
        require([t[1:] for t in args[NS+name]] == inputs and NS+'sgl_exists' not in groups[NS+name],name)
    require([t[1:] for t in args[NS+'hs_exact_exchange_forward']] == inputs+
            [[True,exchange,[exchange]]], 'exchange reduction requires one test')
    algebra = groups[NS+'hs_exact_action_algebra']
    test = groups[NS+'hs_exact_exchange_iff']
    algebra_args = args[NS+'hs_exact_action_algebra']
    require([t[1:] for t in algebra_args[:4]] == inputs and
            [t[0] for t in algebra_args[4:]] == ['sym','zero','off','access','swap'] and
            all(t[1] for t in algebra_args[4:]), 'unexpected action input')
    forbidden = {INPUT+'datum',INPUT+'rows',NS+'rw_at',NS+'rw_marked',NS+'ap_value',
                 NS+'sgl_exists',NS+'rax_solution',NS+'rf_solution',
                 'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'}
    require(not (test & (forbidden | {NS+'am_mul',NS+'dc_marked'})),
            'order equivalence uses recovered geometry')
    require(not (algebra & (forbidden | {exchange,scan,NS+'hs_rectangle',NS+'hs_interchange',
             NS+'hs_col_action',NS+'hs_focus',NS+'dc_marked',NS+'am_inverse'})),
            'action proof imports geometric recovery')
    local = NS+'hs_exact_local'
    require(not (groups[local] & (forbidden | {exchange,scan,NS+'hs_rectangle',NS+'am_mul'})),
            'shorter test imports full recovery')
    for name in ('hs_exact_local_iff','hs_exact_quiet_iff'):
        require([t[1:] for t in args[NS+name]] == inputs and
                not (groups[NS+name] & (forbidden | {NS+'am_mul'})),name)
    for name in ('hs_exact_local_base','hs_exact_local_middle','hs_exact_local_possible',
                 'hs_exact_local_selection','hs_exact_local_decide'):
        extra = [[False,'other',[]]] if name=='hs_exact_local_decide' else []
        require([t[1:] for t in args[NS+name]] == inputs + [[True,local,[local]]] + extra, name)
        require(NS+'sgl_exists' not in groups[NS+name],name+' uses existence model')
        if name!='hs_exact_local_selection':
            require(not (groups[NS+name] & forbidden),name+' uses returned objects')
    require(not args[NS+'hs_exact_local_rule'],'universal decision equivalence has a premise')
    require([t[2] for t in args[NS+'hs_exact_local_record'] if t[1]]==[NS+'rax_solution'],
            'decision record has an extra premise')
    for name in ('hs_exact_slice_local','hs_exact_slice_iff','hs_exact_slice_choice'):
        require([t[2] for t in args[NS+name] if t[1]] ==
                ([exchange] if name=='hs_exact_slice_choice' else [exchange,'Not']) and
                NS+'sgl_exists' not in groups[NS+name],name)
    direction = groups[NS+'hs_exact_table_direction']
    require(not (direction & (forbidden | {NS+'hs_exact_local_possible',NS+'hs_focus',exchange})),
            'direction assumes a completed geometry')
    for suffix,heads in [('direction',['hs_exact_local','Not','sx_quiet']),
                         ('whole',['hs_exact_local','WholeComparison']),
                         ('restrict',['ReturnsAt','hs_exact_exchange','Not'])]:
        n=NS+'hs_exact_table_'+suffix
        require([t[2].split('.')[-1] for t in args[n] if t[1]]==heads and
                NS+'sgl_exists' not in groups[n],n)
    for suffix in ('example','rule'):
        n=NS+'hs_exact_table_'+suffix
        require(not args[n] and NS+'sgl_exists' in groups[n],n)
    sc='Concise.ConstructiveScope.'
    for name in ('scOne_derivation','scOne_complete','scThreshold_rule','scStage_rule'):
        require(db[sc+name][1]=='definition' and sc+name in roots,'search proposition '+name)
    for name in (sc+'scStage_closed',sc+'scThreshold_exact',sc+'scThreshold_complete',
                 NS+'pg_models',NS+'sr_example'):
        require(not args[name],name)
    for name,needs in [(sc+'scThreshold_exact',[sc+'scThreshold_rule',sc+'scOne_derivation']),
                       (sc+'scThreshold_complete',[sc+'scThreshold_exact',sc+'scOne_complete']),
                       (sc+'scStage_closed',[sc+'scStage_exact',NS+'pg_models',sc+'scThreshold_complete'])]:
        require(set(needs)<=groups[name],name+' missing search provider')
    require([t[2] for t in args[NS+'sr_solution'] if t[1]]==[NS+'rax_solution'],
            'counting rows require more than the solution')
    scalar = groups[NS+'hs_axis_product_laws']
    require([t[0] for t in args[NS+'hs_axis_product_laws'] if t[1]] == ['zero','access','swap'] and
            [t[0] for t in args[NS+'hs_axis_product_iff'] if t[1]] == ['zero'],
            'unexpected scalar premise')
    require(not (scalar & (forbidden | {exchange,scan,local,NS+'hs_rectangle',NS+'hs_interchange',
             NS+'hs_col_action',NS+'hs_focus',NS+'rw_motion_reflect',NS+'am_inverse'})),
            'scalar proof imports geometric recovery')
    frame = groups[NS+'hs_exact_scan_split']
    require(not ({INPUT+'datum', INPUT+'rows', NS+'rw_at', NS+'am_mul', NS+'ap_value',
                  'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'} & frame),
            'frame depends on recovered arithmetic or row data')
    direct = groups[NS+'hs_exact_scan_normal']
    require([t[1:] for t in args[NS+'hs_exact_scan_normal']] ==
            [t[1:] for t in args[NS+'hs_exact_scan_split']] + [[True,'Not',['Eq','Not']]],
            'wrong noncollapse premise')
    require(INPUT+'datum' in direct, 'missing datum')
    for name in ('hs_exact_scan_normal','hs_exact_scan_build','hs_exact_scan_class','hs_exact_scan_datum',
                 'hs_exact_rows_identity','hs_exact_exchange_datum','hs_exact_exchange_inverse'):
        n = NS+name
        require(NS+'sgl_exists' not in groups[n] and
                not any(t.startswith((NS+'rax_',NS+'au_',NS+'ac_')) or t.endswith('_solution')
                        for t in groups[n]), 'direct recovery depends on a kernel or model in '+n)
    for end,parts in [
        ('hs_exact_table_direction',['hs_exact_local_middle','hs_exact_local_decide']),
        ('hs_exact_table_iff',['hs_exact_table_entry','hs_exact_table_direction','hs_exact_criterion']),
        ('hs_exact_table_whole',['hs_exact_table_productive','hs_exact_table_return','hs_exact_table_entry']),
        ('hs_exact_table_restrict',['hs_exact_table_entry','hs_exact_table_iff','hs_exact_slice_local']),
        ('hs_exact_table_rule',['hs_exact_table_example','hs_exact_table_restrict','hs_exact_local_possible']),
        ('sr_example',['sr_solution','sr_separate','sr_geometric']),
        ('pg_models',['pg_endpoint']),
        ('hs_axis_product_laws',['hs_axis_product_iff','hs_axis_blank','pmv_join','am_mul']),
        ('hs_exact_quiet_iff',['hs_exact_quiet_axial','hs_focus_second','hs_focus_pull']),
        ('hs_exact_local_possible',['hs_exact_local_decide','hs_axis_direction','hs_exact_local_iff']),
        ('hs_exact_local_selection',['hs_exact_local_middle','hs_exact_local_restore','hs_exact_four_parameters',
         'hs_exact_scan_split','lc_touch','hs_ray_pair']),
        ('hs_exact_slice_local',['hs_exact_slice_col','hs_exact_slice_flip','hs_exact_slice_motion',
         'hs_exact_slice_order','rw_pair','hs_focus_decide']),
        ('hs_exact_slice_choice',['hs_exact_slice_iff','hs_exact_local_selection','hs_exact_slice_local']),
        ('hs_exact_local_rule',['sgl_exists','hs_exact_local_possible','hs_exact_slice_local','hs_exact_slice_iff']),
        ('hs_exact_local_record',['hs_exact_local_rule','hs_exact_truth_total','rbit_agree','au_both']),
        ('hs_exact_exchange_iff',['hs_exact_scan_names','hs_exact_exchange_joint',
         'hs_exact_exchange_forward','hs_rectangle_order','hs_orbit_roots','hs_focus_axial']),
        ('hs_exact_exchange_datum',['hs_exact_exchange_iff','hs_exact_scan_datum']),
        ('hs_exact_action_algebra',['rw_motion_reflect','am_mul','pmv_join','rb_shift_back','sc_origin']),
        ('hs_exact_exchange_inverse',['hs_exact_action_algebra','hs_exact_exchange_parts']),
        ('hs_exact_exchange_fold',['hs_exact_exchange_inverse','hs_exact_scan_faces','hs_exact_decode',
         'hs_exact_readback','hs_report','hs_exact_four_parameters','hs_exact_scan_split']),
        ('hs_exact_exchange_model',['hs_exact_exchange_datum','hs_exact_exchange_fold']),
        ('hs_exact_truth',['hs_exact_truth_total','hs_exact_truth_literal','hs_exact_truth_sections',
          'hs_exact_division','hs_exact_profile','hs_exact_criterion']),
        ('hs_exact_rotation_gap',['hs_ray_turn','ls_input','rw_fixed']),
        ('hs_exact_square_gap',['hs_field_col_missing','hs_pencil_commute','rw_motion_reflect']),
        ('hs_exact_scan_split',['hs_exact_scan_names','hs_focus_hom','hs_focus_plane',
         'hs_rectangle_leg','hs_rectangle_order','hs_alt_grid','il_turn','dc_move_shift',
         'dc_grid_at','dc_marked']),
        ('hs_exact_scan_normal',['hs_exact_scan_split','ixc_restore','rw_restore','ls_input']),
        ('hs_exact_scan_build',['hs_rectangle_of','hs_frame_supply','hs_orbit_factor',
         'hs_pencil_commute','hs_col_perp','hs_col_axis','hs_col_flat']),
        ('hs_exact_scan_datum',['hs_exact_scan_normal','hs_exact_scan_build','rw_fixed']),
        ('hs_exact_rows_identity',['hs_exact_name','hs_exact_scan_normal','am_congr']),
        ('hs_exact_null',['hs_exact_scan_class','hs_exact_bit_distinction','hs_exact_scan_datum']),
        ('hs_exact_live_record',['hs_exact_live','hs_exact_scan_faces','hs_exact_four_parameters',
         'hs_exact_readback','hs_exact_profile','hs_report','hs_exact_scan_split','hs_exact_scan_normal']),
        ('hs_exact_substitution',['hs_exact_all_contexts','hs_exact_profile','hs_exact_verified']),
        ('hs_exact_mixed',['hs_exact_logic_points','hs_exact_all_contexts']),
        ('hs_exact_admission_pairs',['hs_exact_admission','hs_path_growth','cl_two_iff']),
        ('hs_exact_real_separation',['hs_exact_admission_failure','hs_exact_admission_scale','hs_heat_real_gap']),
        ('hs_exact_skew_separation',['hs_exact_admission_failure','hs_exact_admission_scale','hs_heat_skew_gap']),
        ('hs_exact_incomparable',['hs_exact_admission','hs_exact_decode','hs_path_models']),
        ('hs_exact_joint_selection',['hs_exact_four_parameters','hs_exact_normalize',
         'hs_exact_cancel_scale','hs_exact_frame_return','hs_exact_axis_inverse','rax_degree']),
        ('hs_exact_arithmetic',['hs_exact_bit_operations','hs_exact_verified',
         'hs_exact_scalar_graphs','hs_exact_axis_inverse','hs_exact_bit_names']),
        ('hs_exact_geometry',['hs_exact_point_test','hs_exact_line_test','hp_line_iff',
         'hs_exact_region','rball_greatest','hs_comparison_unique','hs_exact_metric_return']),
        ('hs_exact_common_model',['hs_exact_geometry','hs_exact_scalar_graphs','hs_exact_axis_inverse',
         'hs_exact_four_parameters','hs_exact_repeat','hs_exact_frame_return','hs_exact_decode',
         'hs_exact_bit_operations','hs_exact_readback','hs_exact_register','hs_exact_metric_return']),
        ('hs_exact_fixed_table',['hs_exact_row_names','hs_rebuild_at','hs_rebuild_fixed','hs_rebuild_unique']),
        ('hs_exact_one_table',['hs_exact_separate','hs_name_separate','hs_name_index',
         'hs_path_pair','hs_exact_decode','rw_transfer']),
        ('hs_exact_expansion',['hs_exact_separate','hs_exact_return_placements','hs_heat_quarter',
         'hs_heat_ceiling','hs_path_growth','hs_point_paths','hs_path_record']),
        ('hs_exact_record_strength',['hs_exact_criterion','hs_report','hs_exact_readback']),
        ('hs_exact_recorded_model',['hs_exact_criterion','hs_report','hs_exact_readback']),
        ('hs_exact_register',['hs_exact_verified','rax_register'])]:
        require({NS+p for p in parts}<=groups[NS+end],end+' missing provider')
    def stats(label,names):
        th = names & args.keys()
        counts = [sum(t[1] for t in args[n]) for n in th]
        return (label,len(names),len(th),sum(not args[n] for n in th),
                counts.count(0),len(th)-counts.count(0),sum(counts))
    summary=[('scope','declarations','theorems','no_outer_binders','no_prop_binders',
              'with_prop_binders','prop_binders')]
    summary.extend([stats('archive',old), stats('added',fresh), stats('union',set(db)),
                    stats('selected_roots',roots), stats('root_closure',used),
                    stats('literal_scan',groups[scan]), stats('scan_frame',frame),
                    stats('scan_to_datum',direct),stats('scan_iff_datum',groups[NS+'hs_exact_scan_datum']),
                    stats('literal_exchange',groups[exchange]),stats('exchange_iff_scan',test),
                    stats('exchange_iff_datum',groups[NS+'hs_exact_exchange_datum']),
                    stats('action_algebra',algebra),stats('exchange_fold',groups[NS+'hs_exact_exchange_fold']),
                    stats('scalar_laws',scalar)])
    for suffix in ('quiet_iff','local_base','local_middle','local_possible','local_selection','slice_local',
                   'slice_iff','slice_choice','local_rule','local_record','table_direction','table_entry',
                   'table_iff','table_whole','table_restrict','table_example','table_rule'):
        summary.append(stats(suffix,groups[NS+'hs_exact_'+suffix]))
    search = verify_bridge.replay_inputs
    names = search.material(extended=sentence)[1]
    probes = {n for n,v in names.items() if v[0] in search.PROBES}
    summary.extend([stats('probes',probes),stats('arithmetic_search',names.keys()-probes),
                    stats('search_roots',set(names)),stats('counting_model',groups[NS+'sr_example']),
                    stats('stage_comparison',groups[sc+'scStage_closed'])])
    require(len(old_theorems)+summary[2][2]==registered,'theorem overlap')
    return groups, args, summary

def declaration_rows(prior, result, groups, args):
    """One ID per replay input. Binder heads and edges use the same IDs."""
    total,_,registered,both,_,_,delta,_ = result
    with (SIGNED/'inventory.tsv').open() as f:
        signed = {r['name']:r['module'] for r in csv.DictReader(f,delimiter='\t')}
    signed.update({n:v[0] for n,v in verify_bridge.replay_inputs.material()[1].items()})
    db = dict(prior)
    for n,kind,deps in delta:
        require(n not in db,n)
        db[n] = (signed.get(n,'standalone'),kind,'',deps)
    require(len(db)==total and registered==both==len(args),'wrong declaration counts')
    ids = {n:i for i,n in enumerate(sorted(db),1)}
    rows = [('id','name','module','kind','source','selected_root','outer_binders','prop_binders',
             'proposition_arguments','action_algebra','exchange_iff_scan','scan_frame',
             'exchange_iff_datum','exchange_fold','scalar_laws','local_possible','local_selection',
             'slice_choice','local_rule','direct_dependencies')]
    scope = [groups[NS+'hs_exact_'+s] for s in
             ('action_algebra','exchange_iff','scan_split','exchange_datum','exchange_fold')]
    scope += [groups[NS+s] for s in ('hs_axis_product_laws','hs_exact_local_possible',
              'hs_exact_local_selection','hs_exact_slice_choice','hs_exact_local_rule')]
    for n,i in ids.items():
        module,kind,_,deps = db[n]
        require((n in args)==(kind=='theorem'), 'wrong theorem class '+n)
        outer,number,labels = '-','-','-'
        if n in args:
            props=[]
            for pos,(name,is_prop,head,_) in enumerate(args[n],1):
                if not is_prop:
                    continue
                require(not any(c in name for c in ':,\t\n'),n)
                require(head in ids or head in ('forall','other'),'unresolved premise head '+n)
                props.append(f'{pos}:{name}:{ids.get(head,head)}')
            outer,number,labels = len(args[n]),len(props),','.join(props) or '-'
        require(set(deps)<=ids.keys(),'unresolved proof edge '+n)
        rows.append((i,n,module,kind,'archive' if n in prior else 'addition',int(n in groups),
                     outer,number,labels,*(int(n in nodes) for nodes in scope),
                     ','.join(str(ids[d]) for d in sorted(deps)) or '-'))
    return rows

def coverage(groups,args):
    files = {p.stem:p.read_text() for p in sorted(SIGNED.glob('*.lean'))}
    inventory = source_check.inventory(files)
    require((SIGNED/'inventory.tsv').read_text()==inventory,'stale signed inventory')
    source = csv.DictReader(inventory.splitlines(),delimiter='\t')
    rows=[('module','line','kind','name','standalone','outer_binders','prop_binders',
           'prop_heads','dependency_closure','uses_existence_model','full_module')]
    seen=set()
    for r in source:
        n=r['name']
        require(n not in seen,n)
        seen.add(n)
        require(n in groups,'missing signed declaration '+n)
        a=args.get(n,[])
        props=[b[2].split('.')[-1] for b in a if b[1]]
        require((r['kind']=='theorem')==(n in args),n)
        tail=['checked',len(a) if n in args else '-',len(props) if n in args else '-',
              ','.join(props) or '-',len(groups[n]),'yes' if NS+'sgl_exists' in groups[n] else 'no']
        rows.append((r['module'],r['line'],r['kind'],n.split('.')[-1],*tail,r['status']))
    search = verify_bridge.replay_inputs.material()[1]
    require(not seen.intersection(search),'overlapping signed and search declarations')
    require(all(n in seen or n in search for n in groups if n in args),'unmapped standalone theorem')
    require(seen=={n for n in groups if n.startswith((NS+'hs_',NS+'hp_'))},'signed inventory mismatch')
    return rows

def search_coverage(groups,args):
    """Preserve both names for every explicitly declared search object."""
    rows = [('module','line','kind','source_name','replay_name','standalone',
             'outer_binders','prop_binders','dependency_closure','full_module')]
    for n,(m,line,kind,original) in verify_bridge.replay_inputs.material()[1].items():
        require(n in groups,'missing search declaration '+n)
        require((kind=='theorem')==(n in args),'search theorem mismatch '+n)
        count = (len(args[n]),sum(b[1] for b in args[n])) if n in args else ('-','-')
        rows.append((m,line,kind,original,n,'checked',*count,len(groups[n]),'pending'))
    return rows

def geometry_fields(source, first, last, sep, offset=0):
    """Locate top-level conjuncts or constructor arguments in SignedReport."""
    begin = source.index(first,offset) + len(first)
    end = source.index(last,begin)
    s = source[begin:end]
    require('/-' not in s and '--' not in s and '"' not in s, 'unexpected geometry syntax')
    close = {'(':')','⟨':'⟩','{':'}','[':']'}
    stack=[]
    out=[]
    start=0
    for i,c in enumerate(s+sep):
        if c in close:
            stack.append(close[c])
        elif c in close.values():
            require(stack and stack.pop()==c,'unbalanced geometry delimiter')
        elif c==sep and not stack:
            field=s[start:i].strip()
            require(field, 'empty geometry field')
            line=1+source.count('\n',0,source.index(field,begin+start))
            out.append((line,' '.join(field.split())))
            start=i+1
    require(not stack and start==len(s)+1,'incomplete geometry inventory')
    return out

def geometry(groups):
    """A source index for the one kernel-checked conjunction, not 125 new theorems."""
    src=(SIGNED/'SignedReport.lean').read_text()
    terms=geometry_fields(src,'def hs_geometry (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=',
                          '\ntheorem hs_report ','∧')
    start = src.index('\ntheorem hs_report ')
    stop = src.index('\ntheorem hs_recorded ',start)
    require(src.count('exact ⟨o,f,',start,stop)==1,'ambiguous geometry proof')
    proofs=geometry_fields(src,'exact ⟨o,f,','⟩\n\ntheorem hs_recorded ',',',start)
    require(len(terms)==len(proofs)==125,'wrong geometry conjunct count')
    report=groups[NS+'hs_report']
    require(NS+'hs_geometry' in report and NS+'hs_report' in groups[NS+'hs_exact_recorded_model'],
            'missing geometry dependency')
    rows=[('number','statement_line','proof_line','statement','constructor_argument','signed_references')]
    for i,((line,statement),(loc,proof)) in enumerate(zip(terms,proofs),1):
        names=sorted(set(re.findall(r'\b(?:hs|hp)_\w+',proof)))
        require(all(NS+name in report for name in names),'missing geometry proof '+str(i))
        rows.append((i,line,loc,statement,proof,','.join(names) or '-'))
    return rows

def main():
    require(sys.argv[1:] in ([],['--refresh']),'only --refresh is supported')
    db,types=ledger()
    result=verify_bridge.main([])
    groups,args,summary = reconcile(db,types,result)
    signed=coverage(groups,args)
    datum = datum_rows(db,args,result)
    for name,rows in [('combined.tsv',summary),('datum.tsv',datum),('signed-coverage.tsv',signed),
                      ('search-coverage.tsv',search_coverage(groups,args)),('geometry.tsv',geometry(groups)),
                      ('declarations.tsv',declaration_rows(db,result,groups,args))]:
        path=HERE/name
        text=''.join('\t'.join(map(str,row))+'\n' for row in rows)
        if '--refresh' in sys.argv:
            path.write_text(text)
        require(path.read_text()==text,'stale '+name)
    print('Verified archive and selection totals, dependencies and coverage from saved evidence.')
    print('Signed theorems by standalone status:',
          {k:sum(r[2]=='theorem' and r[4]==k for r in signed) for k in ['checked','pending']})

if __name__=='__main__':
    main()
