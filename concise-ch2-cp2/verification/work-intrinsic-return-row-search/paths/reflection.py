"""Audit the additional finite tests, geometric return and literal comparison.
Reads saved receipts. No Lean invocation or project imports.
"""
import csv
import sys
from combined import HERE, NS, ledger, reconcile, require, verify_bridge

SC = 'Concise.ConstructiveScope.'
MIX = 'Concise.MixedRows.'
HIST = 'Concise.Front.Filter.'
ADMISSION = {
    NS+'hs_admitted_axis': ['hs_face','Trial'],
    NS+'hs_admitted_trial': ['hs_face','Trial','Productive'],
    NS+'hs_admitted_transition': ['hs_face','FullReply'],
    NS+'hs_admitted_pair': ['Bridge','ir_carry','LinkedPair'],
    NS+'hs_admitted_transport': ['Bridge','ir_carry','Transport'],
    NS+'hs_admitted_lift': ['Bridge','ir_carry','DistinctAxis','other','other','other','Trial'],
    NS+'hs_admitted_start': ['rax_solution','DistinctAxis'],
    NS+'hs_admitted_productive': ['rax_solution','DistinctAxis'],
    NS+'hs_admitted_rows': ['rax_solution','DistinctAxis'],
}

SPECS = {
    SC+'scFold_compile': ('hs hc','scFin_compile scThreshold_bounded scThreshold_grows'),
    SC+'scFold_single': ('','scFold_compile scClean_derivation_iff scThreshold_exact'),
    SC+'scFold_zero': ('','scFold_single scCut_wrap scCut_transfer scOne_agree'),
    NS+'sr_fold_union': ('h grows','hs_exact_slice_possible hs_exact_slice_truth scFin_decided'),
    NS+'sr_fold_complete': ('h','sr_fold_union scFold_single scOne_agree'),
    NS+'sr_fold_first': ('h hs hc','hs_exact_slice_truth scThreshold_best scThreshold_bounded scTurn_converges'),
    NS+'sr_fold_motion': ('w read pin hs hc pd v','sr_motion_read scThreshold_point hs_exact_scan_build hs_exact_exchange_iff'),
    NS+'sr_fold_table': ('r h hs hc t','hs_exact_table_restrict scThreshold_possible scThreshold_trace hs_exact_readback'),
    NS+'sr_fold_rule': ('r h','hs_exact_table_restrict hs_exact_slice_possible scThreshold_exact'),
    NS+'sr_fold_record': ('r h','sr_recovery_build sr_fold_motion sr_fold_rule hs_exact_register'),
    NS+'sr_fold_model': ('','hs_exact_geometry_entry hs_exact_separate sr_fold_record hs_exact_table_restrict'),
    NS+'hs_recenter_pair': ('s diff','hs_focus_hom hs_focus_path hs_focus_transport hs_focus_twins hs_col_chain'),
    NS+'hs_recenter_contacts': ('s hit','hs_focus_wide hs_focus_axial hs_focus_unique hs_focus_split'),
    NS+'hs_recenter_event': ('s hit','hs_recenter_pair hs_recenter_contacts hs_col_flip hs_col_chain'),
    NS+'hs_recenter_move': ('sym zero turn joint g xu yv al off','hs_col_pivot hs_unit_transport lc_touch hs_focus_pair'),
    NS+'hs_twice_pin': ('zero root law','pmv_join hs_exact_id hs_shift_blank'),
    NS+'hs_twice_order': ('sym zero root miss law a a a a a a a','hs_twice_pin hs_pair_faithful rw_pair_congr rb_shift_back'),
    NS+'hs_twice_forward': ('full a a a a a','hs_rectangle_order hs_exact_exchange_joint hs_orbit_reflect rw_pair_congr'),
    NS+'hs_twice_criterion': ('','hs_recenter_event hs_recenter_move hs_twice_order hs_twice_forward hs_focus_outside'),
    NS+'hs_echo_full': ('r copy','cl_combine paired_probes'),
    NS+'hs_echo_link': ('r full xy diff','pp_root cl_history flip probe_equal paired_probes cancel_right'),
    NS+'hs_echo_criterion': ('r','hs_echo_link hs_echo_full hs_exact_admission hs_heat_full'),
    NS+'hs_echo_normal': ('r rx ry ny','aligned_axis swap'),
    NS+'hs_echo_orbit': ('r rx ry ru rv','hs_echo_normal linked_join linked_reverse probe_equal paired_probes'),
    NS+'hs_echo_hit': ('r rx ry nx ny','hs_echo_normal cl_test paired_probes'),
    NS+'hs_echo_reverse': ('r rx ry ij ji same','hs_echo_hit hs_echo_orbit flip live'),
    NS+'hs_echo_all': ('whole','hs_echo_reverse hs_echo_criterion hs_echo_full cl_all'),
    NS+'hs_echo_both': ('r full pair xu yv','hs_group_duality ro_sign_labels paired_probes'),
    NS+'hs_echo_store': ('r store','hs_echo_reverse cl_store'),
    NS+'hs_echo_sparse': ('zero place yes no','chain_at_prepend JointRead SaturatedRead total_on_line'),
    NS+'hs_echo_contrast': ('r','hs_strict_stage single datum_functional'),
    NS+'hs_echo_direction': ('r','hs_echo_contrast hs_echo_sparse'),
    NS+'hs_echo_recovery': ('zero turn root law move yes no','hs_echo_sparse hs_twice_order hs_exact_quiet_iff'),
    NS+'hs_echo_every': ('whole','hs_echo_all hs_echo_reverse hs_path_witness cl_all'),
    NS+'hs_echo_datum': ('','hs_echo_all hs_exact_one_table hs_exact_admission_point'),
    NS+'hs_echo_record': ('r','hs_echo_criterion hs_echo_every hs_echo_direction hs_exact_readback hs_path_growth'),
    NS+'hs_column_pair': ('h','SymmetryPairing LinkedPair'),
    NS+'hs_column_entry': ('h','hs_column_pair JointEntry'),
    NS+'hs_column_read': ('','hs_column_entry hs_column_pair Address JointTrack JointStop'),
    NS+'hs_column_output': ('read','JointTrack Radial'),
    NS+'hs_column_raw': ('','hs_column_read hs_column_output'),
    NS+'hs_column_motion': ('','joint_read_rows ChainAt chain_at_self variation_self'),
    NS+'hs_column_orbit': ('','hs_column_raw hs_column_motion'),
    NS+'hs_retention_max': ('fs live','Batch le_total'),
    NS+'hs_retention_expands': ('up','hs_retention_max script_sign_image cl_pairs cl_union'),
    NS+'hs_retention_matching': ('one','hs_fold_pattern hs_echo_direction px_contact'),
    NS+'hs_retention_example': ('','hs_retention_matching hs_retention_expands'),
    NS+'hs_admitted_axis': ('valid w','hs_face_at regular hs_common_unit hs_exact_criterion'),
    NS+'hs_admitted_trial': ('valid w prod','hs_admitted_axis stop_thin kp_rows hs_name_point'),
    NS+'hs_admitted_transition': ('valid reply','hs_admitted_trial kp_free_expand clean hs_mates kp_link_eq'),
    NS+'hs_admitted_closure': ('','hs_admitted_trial hs_rebuild_fixed hs_exact_admission hs_from_compact'),
    NS+'hs_admitted_reply': ('','hs_admitted_closure hs_admitted_transition kp_link_eq'),
    NS+'hs_admitted_exclude': ('sep bad','hs_face_runs hs_exact_criterion'),
    NS+'hs_admitted_pair': ('g k m','ir_line ir_push LinkedPair'),
    NS+'hs_admitted_transport': ('g k m','ir_total ir_onto Transport'),
    NS+'hs_admitted_lift': ('g k pin de df da w','hs_admitted_pair hs_admitted_transport ir_aligned ir_push_row'),
    NS+'hs_admitted_start': ('s pin','hs_admitted_lift hs_exact_decode hs_name_index hs_name_separate'),
    NS+'hs_admitted_datum': ('','hs_admitted_start hs_rebuild_kept hs_admitted_axis hs_exact_decode'),
    NS+'hs_admitted_productive': ('s pin','hs_admitted_trial hs_name_point hs_admitted_transition hs_mates'),
    NS+'hs_admitted_rows': ('s pin','hs_admitted_productive hs_name_separate hs_name_at ir_carry'),
    NS+'hs_admitted_record': ('','hs_admitted_datum hs_report hs_exact_repeat hs_exact_readback pure_record_read'),
    NS+'hs_admitted_model': ('','hs_exact_table_example hs_admitted_productive hs_exact_units au_both sgl_exists'),
    NS+'hs_admitted_alias': ('','hs_name_obstruction hs_admitted_start hs_admitted_productive'),
    NS+'hs_admitted_history': ('','hs_admitted_reply hs_exact_units hs_group_duality hs_rebuild_fixed'),
    NS+'hs_admitted_cycle': ('','hs_admitted_history hs_exact_one_table hs_exact_admission_point'),
    NS+'hs_admitted_rejected': ('','hs_admitted_exclude hs_retention_example hs_prior_range'),
    NS+'hs_echo_model': ('','hs_echo_record hs_exact_table_example au_both sgl_exists'),
    NS+'hs_fold_zero': ('','hs_local_cross hs_local_unique hs_axis_product_iff hs_focus_orbit hs_exact_quiet_iff'),
    NS+'hs_fold_zero_pair': ('','hs_fold_zero hs_local_adjoint hs_axis_direction hs_col_read'),
    NS+'hs_store_probe': ('sym p bt hit','rw_same rw_column'),
    NS+'hs_store_silent': ('s same','hs_store_probe hs_local_probe hs_exact_local_decide pmv_join rw_motion_reflect'),
    NS+'hs_store_on_line': ("s ea eb at' bt",'ge_touch hs_exact_exchange_joint'),
    NS+'hs_store_two': ('s d row ne left right','hs_store_on_line hs_store_silent hs_exact_local_decide'),
    NS+'hs_store_outside': ('s d row blank one store','hs_store_two probes_under'),
    NS+'hs_fold_store': ('s d row blank one store','hs_store_outside hs_exact_local_iff'),
    NS+'hs_growth_step': ('r h nn','hs_exact_table_restrict hs_strict_stage script_sign_image cl_pairs'),
    NS+'hs_growth_store': ('r h nn','hs_fold_store hs_local_contact hs_exact_slice_iff hs_path_growth'),
    NS+'hs_growth_run': ('r h nn','hs_growth_step hs_growth_store hs_store_on_line hs_store_outside'),
    NS+'hs_growth_rule': ('','hs_growth_step hs_exact_table_example hs_exact_local_possible hs_exact_slice_iff'),
    NS+'hs_repeat_axis': ('s p q et','hs_local_adjoint hs_local_hermitian hs_exact_local_base'),
    NS+'hs_repeat_fresh': ('w pin k l fin','script_sign_image hs_unit_growth ap_coordinates hs_local_probe'),
    NS+'hs_repeat_cells': ('k l read','ac_compact ac_partner'),
    NS+'hs_repeat_return': ('datum','hs_repeat_fresh hs_repeat_axis hs_repeat_cells hs_exact_readback au_both'),
    NS+'hs_repeat_datum': ('','hs_repeat_return hs_fold_pattern hs_local_contact'),
    NS+'hs_repeat_pack': ('fin supply','insert'),
    NS+'hs_repeat_outputs': ('sol pin fin','hs_output_rows hs_output_star cl_pairs script_sign_image'),
    NS+'hs_repeat_batch': ('datum','hs_repeat_pack hs_repeat_outputs hs_repeat_return pure_record_read au_both'),
    NS+'hs_repeat_extension': ('','hs_repeat_batch hs_repeat_datum'),
    NS+'hs_repeat_model': ('','hs_repeat_batch pure_record_read sgl_exists au_both'),
    NS+'hs_fold_pattern': ('','hs_exact_exchange_datum hs_local_orthogonal'),
    NS+'hs_fold_levels': ('datum','hs_exact_criterion hs_local_contact hs_local_orthogonal hs_decode_unique hs_face_order hs_exact_readback'),
    NS+'hs_fold_levels_model': ('','hs_fold_levels sgl_exists pure_record_read au_both'),
    NS+'hs_local_reciprocity': ('','hs_exact_local rw_motion_return hs_axis_direction bridge_chain'),
    NS+'hs_local_probe': ('s ea','hs_exact_local_middle hs_exact_exchange_joint ge_touch'),
    NS+'hs_local_separate': ('s ea eb same','hs_local_probe'),
    NS+'hs_local_unique': ('s p q','hs_local_separate hs_exact_local_base'),
    NS+'hs_local_pull': ('s ex h hy ax','rw_motion_reflect hs_exact_local_base'),
    NS+'hs_local_transfer': ('s full','ap_total ah_anisotropic hs_exact_scan_split'),
    NS+'hs_local_pairing': ('s','hs_local_pull hs_local_transfer hs_local_unique hs_exact_local_possible'),
    NS+'hs_local_contact': ('s','hs_local_pairing hs_local_probe ge_touch'),
    NS+'hs_local_adjoint': ('s ea','hs_local_pull hs_local_unique rb_shift_back'),
    NS+'hs_local_hermitian': ('s p','hs_local_adjoint hs_local_unique rw_motion_reflect'),
    NS+'hs_local_length': ('s','hs_local_pairing hs_local_hermitian'),
    NS+'hs_local_branch': ('s','hs_exact_local_decide hs_exact_local_iff ge_touch'),
    NS+'hs_local_cross': ('full','hs_focus_second hs_focus_axial hs_focus_meet'),
    NS+'hs_local_orthogonal': ('s','hs_local_cross hs_local_branch hs_local_pull hs_local_unique'),
    NS+'hs_local_stable': ('s nn','hs_local_contact hs_exact_local_decide'),
    NS+'hs_local_slice_pairing': ('h nn','hs_local_stable un_value hs_local_orthogonal hs_exact_slice_truth'),
    NS+'hs_one_entry': ('d unit back hit','hs_exact_name hs_rebuild_valid hs_lengths_solution hs_rebuild_select hs_exact_repeat'),
    NS+'hs_one_datum': ('','hs_exact_scale_datum hs_exact_scale_test hs_one_entry hs_exact_criterion'),
    NS+'hs_one_local': ('test a','hs_exact_local_base am_one_left'),
    NS+'hs_one_slice': ('r h nn','hs_one_local hs_one_entry hs_exact_table_restrict hs_exact_slice_truth'),
    NS+'sr_fold_unit': ('r h hs hc t','hs_one_slice scThreshold_possible scThreshold_trace'),
    NS+'sr_fold_unit_rule': ('r h','sr_fold_unit scOne_agree'),
    NS+'sr_fold_unit_model': ('','sr_fold_model sr_fold_unit_rule hs_exact_register hs_exact_readback'),
    MIX+'recover': ('proof small ext insert casesP maps test lab bad',
                    'absorbOfTail finiteFailures finiteSuccesses outside restore'),
    HIST+'mixedTailReduced': ('e d b k i f','recover restrictTest splitTruth'),
    HIST+'mixedTailExact': ('e d h f','mixedTailReduced finiteInputs'),
    HIST+'mixedTailTransport': ('names','mixedTailExact'),
}


def compare(previous, current, groups, args, names):
    """Validate the old graph, extra roots, and precise input boundaries."""
    def edges(v):
        return {n:(k,sorted(d)) for n,k,d in v[-2]}
    old,new=edges(previous),edges(current)
    require(all(new.get(n)==v for n,v in old.items()),'prior edges changed')
    classified={n:(k,b) for n,k,b in current[-1]}
    require(all(classified.get(n)==(k,b) for n,k,b in previous[-1]),'prior binder change')
    delta=new.keys()-old.keys()
    require(delta & groups.keys()==names.keys(),'wrong new roots')
    require(current[0]-previous[0]==len(delta) and current[2]-previous[2]==len(delta & args.keys()),
            'wrong addition count')
    require(set(SPECS)<=names.keys(),'required declarations missing')
    logic={n for n,(m,_,_) in names.items() if m not in verify_bridge.fold_inputs.MODULES}
    search=set(verify_bridge.replay_inputs.material(extended=True)[1])
    for n in names.keys()-logic:
        if n.startswith((NS+'hs_one_',NS+'hs_local_',NS+'hs_fold_',NS+'hs_store_',NS+'hs_repeat_',
                         NS+'hs_growth_',NS+'hs_recenter_',NS+'hs_twice_',NS+'hs_echo_',
                         NS+'hs_column_',NS+'hs_retention_',NS+'hs_admitted_')):
            require(not groups[n].intersection(search),'arithmetic assumption in geometric proof')
        if n.startswith(NS+'hs_column_') or n in (NS+'hs_retention_max',NS+'hs_retention_expands'):
            forbidden={'Trial','ReturnsAt','WholeComparison','Spine','hs_exact_local','rw_marked',
                       'rax_solution','hs_rebuild','datum'}
            require(not {d.split('.')[-1] for d in groups[n]}.intersection(forbidden),
                    'geometric return in preliminary table proof '+n)
        if n.startswith(NS+'hs_local_'):
            require(NS+'hs_exact_local' in groups[n],'missing local condition')
            if n not in {NS+'hs_local_slice_pairing'}:
                require(not groups[n].intersection({'Concise.ContactInput.datum',NS+'hs_rebuild',
                    NS+'rax_solution'}),'local proof relies on full solution '+n)
            if n in {NS+'hs_local_'+k for k in ('reciprocity','probe','separate','unique','pull',
                                                'adjoint','hermitian','branch')}:
                require(NS+'rw_marked' not in groups[n],'chart used in direct local calculation '+n)
        if n==NS+'hs_one_local':
            require(not groups[n].intersection({'Concise.ContactInput.datum',NS+'hs_rebuild',
                NS+'rax_solution',NS+'rw_marked'}),'neutral action assumes full geometry')
        require(n in SPECS and not groups[n].intersection(logic),'logical assumption in search proof '+n)
        if n.startswith((NS+'hs_store_',NS+'hs_recenter_',NS+'hs_twice_')) or n in (
                NS+'hs_fold_store',NS+'hs_repeat_axis',NS+'hs_fold_zero',NS+'hs_fold_zero_pair',
                NS+'hs_echo_sparse',NS+'hs_echo_recovery'):
            require(not groups[n].intersection({NS+'rw_marked',NS+'rax_solution',NS+'hs_rebuild',
                'Concise.ContactInput.datum'}),'chart or solution in geometric test '+n)
        if n in (NS+'hs_echo_sparse',NS+'hs_echo_recovery'):
            require(not {d.split('.')[-1] for d in groups[n]}.intersection(
                {'ReturnsAt','WholeComparison','Trial','Spine','hs_exact_local'}),
                'full return in sparse comparison '+n)
        if n not in (NS+'hs_fold_levels_model',NS+'hs_growth_rule',NS+'hs_repeat_model',NS+'hs_echo_model',
                     NS+'hs_admitted_model'):
            require(NS+'sgl_exists' not in groups[n],'unexpected dependence on the existence model')
    for n,(binders,refs) in SPECS.items():
        require([b[0] for b in args[n] if b[1]]==binders.split(),'unexpected hypotheses '+n)
        if n in ADMISSION:
            require([b[2].split('.')[-1] for b in args[n] if b[1]]==ADMISSION[n],
                    'unexpected admission premises '+n)
        if n==NS+'hs_one_local':
            require([b[2].split('.')[-1] for b in args[n] if b[1]]==['hs_exact_local','Aligned'],
                    'expected a local test and a scalar argument')
        if n in {NS+'hs_local_'+k for k in ('pairing','length','branch','orthogonal','contact')}:
            require([b[2] for b in args[n] if b[1]]==[NS+'hs_exact_local'],'unexpected local premise '+n)
        if n in (NS+'hs_local_reciprocity',NS+'hs_fold_zero',NS+'hs_fold_zero_pair',NS+'hs_twice_criterion'):
            require([b[2] for b in args[n]]==['sort','forall','other','other'],'reciprocity inputs')
        elif n in (NS+'hs_one_datum',NS+'hs_fold_pattern',NS+'hs_repeat_datum',NS+'hs_repeat_extension',NS+'hs_echo_datum',
                   NS+'hs_admitted_closure',NS+'hs_admitted_reply',NS+'hs_admitted_datum',
                   NS+'hs_admitted_record',NS+'hs_admitted_history',NS+'hs_admitted_cycle'):
            require([b[2] for b in args[n]]==['sort','forall'],'criterion inputs')
        elif n in {NS+'hs_column_'+s for s in ('read','raw','motion','orbit')}:
            points=6 if n==NS+'hs_column_read' else 3
            require([b[2] for b in args[n]]==['sort']+['other']*points+['forall'],'column parameters')
        else:
            require(not args[n] or binders,'unwanted outer parameter '+n)
        if n in (NS+'hs_fold_levels',NS+'hs_repeat_return',NS+'hs_repeat_batch'):
            require([b[2] for b in args[n] if b[1]]==['Concise.ContactInput.datum'],'expected datum only')
        if n in (NS+'hs_growth_step',NS+'hs_growth_store',NS+'hs_growth_run'):
            require([b[2].split('.')[-1] for b in args[n] if b[1]]==
                    ['ReturnsAt','hs_exact_exchange','Not'],'unexpected growth premises '+n)
        if n in (NS+'hs_echo_criterion',NS+'hs_echo_record',NS+'hs_echo_contrast',NS+'hs_echo_direction'):
            require([b[2].split('.')[-1] for b in args[n] if b[1]]==['ReturnsAt'],'expected only table return '+n)
        if n in (NS+'hs_echo_all',NS+'hs_echo_every'):
            require([b[2].split('.')[-1] for b in args[n] if b[1]]==['WholeComparison'],'expected only whole comparison '+n)
        short={d.split('.')[-1] for d in groups[n]}
        require(set(refs.split())<=short,'missing supplier '+n+': '+str(set(refs.split())-short))
    for n in (MIX+'recover',HIST+'mixedTailReduced'):
        require(not groups[n].intersection({HIST+'finiteInputs',HIST+'nilAll',
            'Concise.FiniteRules.emptyRow','Concise.FiniteRules.top'}),
            'empty-list hypothesis in reduced comparison')
    for n in (HIST+'tailCalibration',HIST+'tailRemainder'):
        require(n not in groups,'external historical application cannot be credited')
    table=[('module','line','kind','name','outer_binders','prop_binders','proposition_inputs',
            'closure','direct_dependencies')]
    for n in sorted(delta):
        kind,dependencies=new[n]
        source='generated' if n.startswith('Concise.') else 'core'
        mod,line,decl=names.get(n,(source,'-',kind))
        require(kind==('definition' if decl=='def' else decl),'wrong kind '+n)
        outer=number=labels='-'
        if n in args:
            props=[a[0]+':'+a[2].split('.')[-1] for a in args[n] if a[1]]
            outer,number,labels=len(args[n]),len(props),','.join(props) or '-'
        table.append((mod,line,kind,n,outer,number,labels,len(groups[n]) if n in groups else '-',
                      ','.join(dependencies) or '-'))
    return table


def logic_status(table):
    """Join source names to replayed terms and explicitly identify exclusions."""
    source=verify_bridge.fold_inputs.literals.sources(verbose=False)
    require((HERE.parent/'logic/inventory.tsv').read_text()==source,'stale logic source inventory')
    index={r[3]:r for r in table[1:]}
    outside={HIST+'tailCalibration',HIST+'tailRemainder'}
    out=[('module','source_line','kind','name','standalone','prop_binders','inputs')]
    rows=list(csv.DictReader(source.splitlines(),delimiter='\t'))
    require(len(rows)==26 and {r['name'] for r in rows}-index.keys()==outside,'wrong logic coverage')
    for r in rows:
        n=r['name']
        if n in outside:
            status=('outside','-','-')
        else:
            mod,line,kind,_,_,count,labels,_,_=index[n]
            require(kind==('definition' if r['kind']=='def' else r['kind']),'wrong logic declaration kind')
            require((mod=='ComparisonCore' and r['module']=='Comparison') or
                    (mod==r['module']=='MixedRows' and str(line)==r['line']),'wrong logic source')
            status=('checked',count,labels)
        out.append((r['module'],r['line'],r['kind'],n,*status))
    return out


def rows():
    prior=verify_bridge.main(['--sentence'])
    latest=verify_bridge.main(['--fold'])
    db,types=ledger()
    groups,args,totals=reconcile(db,types,latest,sentence=True,fold=True)
    _,names=verify_bridge.fold_inputs.material()
    table=compare(prior,latest,groups,args,names)
    return [('reflection.tsv',table),('reflection-totals.tsv',totals),('logic-status.tsv',logic_status(table))]


if __name__=='__main__':
    require(sys.argv[1:] in ([],['--refresh']),'expected --refresh or no arguments')
    results=rows()
    excerpt=HERE.parent/'logic'/'ComparisonCore.txt'
    source=verify_bridge.fold_inputs.comparison()
    if '--refresh' in sys.argv:
        excerpt.write_text(source)
    require(excerpt.read_text()==source,'stale comparison excerpt')
    for name,data in results:
        report=HERE/name
        text=''.join('\t'.join(map(str,row))+'\n' for row in data)
        if '--refresh' in sys.argv:
            report.write_text(text)
        require(report.read_text()==text,'stale '+name)
        print(name,len(data)-1,'rows checked.')
