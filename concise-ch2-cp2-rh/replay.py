"""Replay the complete modular checkpoint and RH extension in a fresh trust-zero kernel."""
import gzip
import json
import re
from verify import ROOT, BASE, LOCAL, NATIVE, TREE, require, HEIGHT_FILES, height_data
from check import endpoints
from tools.plan import ALIAS, dependency_closure, sha

NS = ALIAS+'RH.'
STATE = ALIAS.removesuffix('Joint.')
DISTINCT_AXIS = STATE+'DistinctAxis'
HEIGHT_ROOTS = {STATE+n for n in ('joint_height_iff','power_return_iff','joint_height_recovery')}
OUT = ROOT/'verification'
ARITHMETIC = {
    'mirrors': ['mirror_from_datum','mirror_distance','transpose_ratio','transpose_real'],
    'radial_metric': ['metric_from_datum','dual_read_iff','dual_spread','radial_return'],
    'polarization': ['measured_pair','measured_star','measured_action'],
    'whole': ['whole_add','whole_mul','whole_square','count_partition'],
    'lattice': ['lattice_laws'],
    'units': ['four_units','unit_iff_norm','first_atom'],
    'projection': ['denominator_total','denominator_class'],
    'prime': ['prime_iff_atom','prime_independent','first_prime_node'],
    'generation': ['phase_unit','phase_lattice'],
    'motion': ['interchange_iff','root_exists','root_period','visit_unit'],
    'reach': ['frame_cases','walk_lattice'],
    'orbit': ['root_selected','outside_lattice','orbit_laws'],
    'images': ['image_order','image_associate','root_stabilizer'],
    'immediate': ['image_prime','prime_motion'],
    'clearing': ['clears_iff','point_prime','point_class'],
    'realization': ['image_realization','walk_images'],
    'contact': ['contact_example','contact_product'],
    'layers': ['advance_step','visit_counts','walk_whole','whole_fixed','count_cone','proper_layers'],
    'division': ['count_descent','smaller_cancel','whole_round','small_sum','gaussian_division'],
    'generator': ['euclidean_generator','common_greatest'],
    'product': ['prime_product_iff','motion_test_iff'],
    'reduction': ['reduce_presentation','clear_to_node','node_iff_clear','prime_point_iff'],
    'splitting': ['grid_bound','grid_search','divisibility_cases','prime_or_split','prime_induction'],
    'valuation': ['order_unique','order_total','order_zero','order_mul','prime_match'],
    'factorization': ['factor_exists','factor_iff_order','factor_unique','factor_class'],
    'factors': ['factors_from_datum'],
    'grade': ['grade_total','grade_unique','grade_mul','grade_change','grade_strip'],
    'support': ['support_step','finite_prime_support','cofactor_class','finite_parents','finite_incoming'],
    'depth': ['image_cover','cover_iff','depth_iff','level_laws','cover_induction'],
    'levels': ['levels_from_datum'],
    'cells': ['ball_read','reciprocal_match','mixed_read','two_ratios','cell_gain'],
    'conjugate': ['prime_star','grade_star','order_star'],
    'directions': ['direction_unique','normalized_returns','first_direction'],
    'readings': ['readings_from_datum','edge_norm_unique','edge_return'],
    'probe': ['probe_match','probe_reads','probe_total','probe_from_datum'],
    'probe_reverse': ['probe_recover'],
    'probe_iff': ['probe_iff'],
    'pin': ['probe_pin'],
    'labels': ['labels_return','return_labels'],
    'axis': ['axis_return','axis_from_datum','axis_iff'],
    'norm_fibre': ['prime_norm_fibre','norm_orders','norm_grade'],
    'parents': ['prime_parents','prime_parents_norm'],
    'counts': ['factor_euler','insert_power','euler_realize','euler_iff'],
    'euler': ['euler_class','euler_multiply','euler_from_datum'],
    'height': ['height_from_datum','height_return','height_index'],
    'exchange': ['exchange_model'],
    'axis_reverse': ['axis_recover'],
    'axis_turns': ['axis_turns'],
    'small': ['small_counterexample','small_recorded'],
    'frame': ['frame_interchange','presented_at','presented_again','apply_frame'],
    'feedback': ['flag_pin','joined_returns'],
    'registers': ['registers_from_datum','registers_of_ongoing'],
    'recover': ['registers_read','registers_recover'],
    'source_chart': ['chart_records','chart_factor'],
    'orthogonal': ['residual_gram','hs_projection','polar_sides'],
    'minimum': ['polar_minimum','polar_least_iff'],
    'projection_recovery': ['projection_from_datum','projection_model'],
    'polar_columns': ['polar_row_iff','polar_read_iff'],
    'joins': ['join_pole','join_line_iff','join_of_span','join_ray_iff','hp_line_basis'],
    'sides': ['side_ratio','side_vertex','side_line_motion','hp_line_laws'],
    'orientation': ['hp_wrong_slot','hp_scaled_mixed','hp_volume_fixed'],
    'volume_class': ['volume_classification','det_volume','unit_volume_iff','volume_live'],
    'volume_poles': ['volume_pole','volume_spread','hp_riesz_unique'],
    'volume_gram': ['hp_mixed_gram_det','volume_gram'],
    'volume_motion': ['volume_motion','hp_unitary_covariance'],
    'projective': ['projective_from_datum','projective_model'],
    'compact_incidence': ['compact_column_iff','exact_column_iff','incidence_columns','incidence_minor'],
    'real_minors': ['real_diagonal','real_quadrance','exchanged_minor'],
    'bisector': ['bisector_total','bisector_iff','bisector_gap'],
    'bisector_descent': ['bisector_image','bisector_projective','bisector_scale'],
    'bisector_recovery': ['bisectors_from_datum','bisector_model'],
    'cross_ratios': ['cross_domain','cross_unique','cross_volume','cross_matrix','cross_transverse'],
    'quotient': ['cross_lifts','lift_add'],
    'complement': ['complement_laws','complement_member'],
    'pencil': ['pencil_conjugate','pencil_graph','pencil_compatible'],
    'pencil_chart': ['cross_chart','pencil_chart','pencil_turn'],
    'pencil_recovery': ['pencils_from_datum','pencil_model'],
    'gram_cross': ['gram_domain','gram_unique','gram_scale','gram_chart','gram_read'],
    'gram_reversal': ['gram_mirror','gram_reverse'],
    'mirror_ray': ['mirror_column','mirror_exists','mirror_value','mirror_exact','mirror_examples'],
    'wedge_energy': ['exterior_energy','mirror_energy'],
    'reversal': ['reversal_from_datum','reversal_model'],
    'words': ['word_edge','word_snoc','word_map','word_zip','word_telescope','reindex_product'],
    'cycles': ['cycle_domain','cycle_scale','cycle_reverse','cycle_unique','cycle_live'],
    'triangle': ['cycle_pair','triangle_ratio','triangle_reverse','triangle_cycle','triangle_word'],
    'based_triangles': ['spoke_gauge','based_triangles'],
    'amplitudes': ['root_product','normalized_word','cycle_amplitude','cycle_norm'],
    'kernel_cycle': ['compact_cycle','ball_cycle','compact_holonomy','partner_holonomy'],
    'insertion': ['triangle_force','triangle_insert','mirror_triangle','insertion_iff','insertion_examples'],
    'cycle_recovery': ['cycles_from_datum','cycle_model'],
    'form_bound': ['form_cauchy','partner_trace','ball_cauchy'],
    'cell_bound': ['compact_cells','partner_cells','cube_loss','inverse_loss'],
    'real_trace_loss': ['diagonal_offset','diagonal_balance','cell_trace','table_gap'],
    'unit_packets': ['compact_packet','gauge_packet','unit_orbit','ball_range','ball_minimum'],
    'shell_overlaps': ['compact_overlap','partner_overlap'],
    'bound_recovery': ['bounds_from_datum','bound_model'],
    'signed_shells': ['shell_laws','shell_limit','raw_scale'],
    'frame_orbits': ['shell_orbit','frame_origin','frame_action_unique'],
    'stabilizers': ['fix_classify','fix_compose','fix_realize'],
    'companions': ['companion','companion_unique','carried_next'],
    'frame_turns': ['turn_build','turn_unique','turn_regenerate','frame_square','frame_four'],
    'frame_adjoints': ['frame_skew','frame_hamiltonian'],
    'sections': ['section_value','section_pull','section_return','action_ball','section_rows'],
    'frame_histories': ['event_faces','history_pull','history_four','event_cycle'],
    'markers': ['frame_marker'],
    'frame_recovery': ['frames_from_datum','frame_model'],
    'tilt': ['tilt_basis','tilt_area','area_all'],
    'chart_change': ['chart_difference','chart_step','metric_tensor','response_remainder'],
    'metric_density': ['metric_det','metric_density','response_det','determinant_faces','radial_density'],
    'area_selection': ['column_power','determinant_exponent','area_from_datum'],
    'weight_tower': ['weight_normal','weight_amplitude_add','weight_word','tower_bases'],
    'axis_height': ['axis_height_single','axis_height_unit','height_source_select','height_unit_test','height_frame_iff'],
    'height_presentation': ['height_presentation_iff','height_presentation_closure','axis_height_model'],
    'chart_return': ['chart_return_from_datum','chart_from_height','chart_model'],
    'response_linear': ['blend_sum','back_scale_vector','response_linear'],
    'tangent_form': ['tangent_adjoint','tangent_formula','tangent_positive'],
    'metric_domain': ['normal_direction','normal_read','positive_chart_iff','chart_faces'],
    'connection': ['variation_total','variation_remainder','connection_total','connection_cleared','connection_secant'],
    'curvature_operator': ['curvature_total','curvature_unique','curvature_operator','curvature_rank'],
    'tensor': ['curvature_tensor','tensor_total','tensor_unique','tensor_bisection','tensor_section'],
    'contractions': ['trace_rank','ricci_tensor','scalar_tensor','scalar_regular','scalar_face'],
    'ricci_weight': ['ricci_from_datum','curvature_weight'],
    'ricci_columns': ['ricci_columns','ricci_back','ricci_area','ricci_tables'],
    'curvature': ['curvature_from_datum','ricci_reconstruct','curvature_return_iff','curvature_closure','curvature_model'],
    'chart_lifts': ['unit_lift','lift_single','lift_iff','lift_cocycle_iff','lift_chain'],
    'chart_stabilizer': ['fixed_phase','full_fixes_origin','chart_action_iff','lift_table_iff'],
    'chart_intersection': ['dual_stabilizer','origin_unit','origin_test'],
    'signed_motion': ['moving_between','ball_lift_total','ball_lift_iff','signed_orbit','chart_example'],
    'common_factor': ['common_factor','common_factor_action','paired_move_iff'],
    'chart_measure': ['automorphy_read','automorphy_domain','automorphy_substitution','automorphy_gram','chart_cross'],
    'chart_weights': ['endpoint_phase','endpoint_weights','chart_entry','chart_compact','chart_partner'],
    'chart_word': ['chart_cycle','chart_plus_word','chart_minus_word','chart_kernel_word'],
    'automorphy_laws': ['transport_laws','automorphy_laws','automorphy_shared'],
    'gram_expansion': ['gram_det_scale','gram_det_expand','gram_normalized_total','gram_normalized_at'],
    'gram_edges': ['gram_ratio_at','gram_ratio_total','gram_ratio_pair','gram_loop_cycle','gram_loop_adjoint'],
    'gram_triangle': ['gram_triangle_total','gram_triangle_identity','gram_triangle_compare','phase_example'],
    'gram_cubic': ['diagonal_cubic','centered_cubic','gram_characteristic_value','gram_packet_cubic','gram_constant'],
    'gram_example': ['phase_points','phase_witness','phase_cubic','gram_characteristic_single','phase_disjoint'],
    'gram_gauge': ['outgoing_gauge','gram_triangle_gauge','gram_normalized_gauge','gram_cubic_gauge'],
    'gram_amplitudes': ['gram_unit_representative','gram_unit_matrix','gram_specialization'],
    'gram_return': ['gram_laws','gram_from_datum','gram_model'],
    'projection_graph': ['projector_drop','projector_total','projector_single','projector_fixed','projector_idempotent'],
    'projection_linear': ['projector_add','projector_smul','projector_adjoint','projector_descent','projector_covariance'],
    'projection_center': ['centered_total','centered_adjoint','turned_skew','turned_descent','centered_covariance','turned_covariance'],
    'projection_trace': ['carrier_trace_total','dyad_trace','projector_trace','center_test','center_unique','turned_trace'],
    'projection_path': ['word_projection','projection_dyad','projection_trace','projection_cycle','projection_product_gauge'],
    'projection_pair': ['projector_pair_trace','centered_pair_trace','projector_loop_trace','projector_four'],
    'projection_spread': ['bracket_trace_total','commutator_square','bracket_spread','bracket_reading'],
    'oblique_graph':['oblique_total','oblique_preserves','oblique_idempotent','oblique_add','oblique_smul','oblique_trace'],
    'oblique_adjoint':['oblique_adjoint','oblique_self','oblique_norm_trace'],
    'oblique_skew':['oblique_skew_total','oblique_skew_square','oblique_skew_zero','oblique_excess'],
    'oblique_contractivity':['compact_residual','oblique_one_test','oblique_criterion','oblique_reading'],
    'normalization':['normalized_phase','normalized_cross','triangle_phase'],
    'index_sums':['index_empty','index_next','index_total','index_single','index_exchange','index_mul','index_star'],
    'index_form':['index_pair_total','index_pair_single','index_pair_diag','index_pair_first','index_pair_second'],
    'index_operators':['index_row','hermitian_action','hermitian_eigen','hermitian_orthogonal'],
    'matrix_powers':['index_product_assoc','index_power_commute','index_power_hermitian','index_power_real'],
    'walk_sums':['index_walk_weight','index_walk_trace','index_walk_real'],
    'normalized_walks':['index_routes','index_route_trace','index_normalized_trace'],
    'newton_second':['pair_fold_double','minor_twice','index_newton','index_newton_total'],
    'finite_operators':['index_laws','operator_laws','operator_from_datum','operator_model'],
    'band_labels':['band_cell_iff','band_flip','band_label_total','band_label_unique','band_injective','band_weight','band_read','band_dual'],
    'band_grid':['grid_laws','band_counts','band_dimension_sum','grid_size_laws','band_triangle','band_sum_laws'],
    'band_tensor':['band_tensor_total','band_tensor_weight','band_tensor_dual','band_bidegree','band_adjacent','tensor_laws'],
    'sixth_roots':['sixth_pair','sixth_cube','sixth_norm','sixth_cases','sixth_distinct','sixth_list'],
    'sixth_action':['weight_value_total','weight_value_unique','weight_value_sum','weight_value_inverse'],
    'sixth_period':['six_counts','six_ranks','six_power_iff','sixth_cycle','power_period','six_remainders','sixth_primitive'],
    'band_descent':['weight_negate','weight_tensor','weight_descent','weight_compensate','band_parity'],
    'band_rank':['rank_embed','rank_read_total','rank_read_lock'],
    'band_return':['band_laws','band_from_datum','band_model'],
    'projection_return': ['center_laws','projector_laws','projector_from_datum','projector_model'],
    'automorphy_return': ['automorphy_from_datum','automorphy_model'],
    'observations': ['observed_continue','observed_exact'],
    'reapply': ['frame_chart','reapply','fold_use','fold_after'],
    'refold': ['roster_return','roster_read','refold'],
    'book_return': ['frame_walk','book_return_iff','return_read','return_replay'],
    'book': ['common_model','model_book','book_read'],
    'numbers': ['numbers_from_datum'],
    'turns': ['forced_turns'],
    'orientations': ['turns_from_datum'],
    'arithmetic': ['arithmetic_laws','node_laws'],
    'native': ['native_from_datum'],
    'readback': ['native_iff'],
    'native_model': ['native_model'],
}
GROUPS = {
    **ARITHMETIC,
    'ten_product': ['norm_products','norm_square_sum','norm_hit','signed_ten'],
    'composite_pencil': ['composite_matches','two_pencils'],
    'ten_pencils': ['ten_pencils','ten_from_datum','ten_model'],
    'coefficient_ray': ['coefficient_shift','coefficient_ray'],
    'ray_diamond': ['ray_diamond','ray_from_datum','ray_model'],
    'cycle_diamond': ['cycle_diamond','insertion_from_datum','insertion_model'],
    'weak_label': ['mirror_bound','weak_label_iff','defect_bound','bound_examples'],
    'weak_recovery': ['defect_bound_from_datum','defect_bound_model'],
    'compact_label': ['label_unit','label_iff','label_laws','label_from_datum','label_model'],
    'balance': ['partner_fixed','channel_balance','normalized_casimir_real'],
    'adjoint': ['adjoint_pairing','packet'],
    'casimir': ['casimir_total','casimir_real','channel_diagonal'],
    'modes': ['mode_test','line_examples'],
    'shift': ['shift_iff'],
    'radial': ['prefix_total','prefix_unique'],
    'energy': ['boundary_energy'],
    'boundary': ['boundary_line','boundary_certificate'],
    'first': ['first_boundary'],
    'weyl': ['casimir_fibre','exponent_pair','boundary_swap'],
    'nodes': ['node_laws'],
    'forward': ['forward_fixed','reciprocal_nonzero'],
    'sums': ['sum_remove','image_sum_unique'],
    'transfer': ['image_sum_total','exact_incoming','lifted_fixed','exact_shift_iff','transfer_from_datum'],
    'prime_cells': ['cell_step','cell_unique','cell_multipliers','first_cell_step'],
    'prime_roots': ['prime_step_iff','prime_root','unit_packet','first_packet'],
    'path_order': ['distinct_primes','packet_scale','two_formula','path_dependence'],
    'prime_paths': ['packet_extend','packet_energy','packet_line','packet_laws'],
    'continuant': ['continuant','continuant_three','packet_continuant'],
    'diamond': ['diamond_gap','diamond_zero','diamond_equal','diamond_orders','diamond_value'],
    'trace': ['trace_total','trace_recover','trace_recover_product'],
    'cube': ['cube_orders','cube_formula','cube_readings','all_traces'],
    'composites': ['composite_laws'],
    'columns': ['packet_columns','columns_area','strip_first','interior_trace','cube_diagonal'],
    'order_trace': ['four_swap','trace_agreement','midpoint_agreement','zero_same_image'],
    'loop_energy': ['trace_balance','trace_negative','trace_line'],
    'loop_witness': ['first_trace'],
    'quarter': ['column_turn','scaled_four','matrix_square_iff','scaled_converse'],
    'local_split': ['split_shift','split_defect','split_boundary','adjoint_shift'],
    'local_diamond': ['local_via_iff','local_value','local_laws','mixed_gap','local_witness'],
    'deletion': ['deletion_extension','deletion_change','deletion_return','deletion_total'],
    'paired_coefficients': ['paired_coefficient','coefficient_reality','deletion_joint','real_and_skew'],
    'deletion_laws': ['deletion_laws'],
    'reciprocal': ['reciprocal_fibre','reciprocal_products','reciprocal_cross','reciprocal_cubic'],
    'mixed_contact': ['contact_force','contact_mixed','contact_diagonal'],
    'common_contact': ['common_contact_iff'],
    'coefficient_reflection': ['reflection_laws','reflection_examples'],
    'contact_return': ['contact_laws'],
    'joint_motion': ['read_diamond','read_examples'],
    'joint_deletion': ['deletion_square','deleted_product','read_roots','recover_removed'],
    'joint_readings': ['read_laws'],
    'defect_projection': ['projected_energy','defect_minimum','defect_order'],
    'prime_minima': ['prime_minima','minima_from_datum'],
    'defect_orbit': ['energy_marker','split_markers','marker_orbit'],
    'marker_factors': ['factor_difference','factor_order','marker_motions','marker_factor_unique',
                       'marker_transport','marker_factor_from_datum','marker_factor_model'],
    'defect_projectors': ['short_mirror','compact_commute','mirror_projection_test','pair_compact_iff',
                          'defect_projector_from_datum','defect_projector_model'],
    'deletion_operators':['negative_split','oblique_unit_iff','positive_example','negative_example',
                          'deletion_operator_from_datum','deletion_operator_model'],
    'interval_coefficient':['axis_length_unique','interval_distance','interval_parallelogram','interval_measure',
                            'interval_ratio','interval_from_split','interval_roots','interval_coefficient'],
    'interval_projectors':['interval_joint_excess','interval_laws','interval_from_datum','interval_model'],
    'product_adjoint':['projector_self','product_adjoint','form_adjoint_single','product_self_iff',
                       'product_read_real','product_oblique_scale','product_adjoint_read','product_adjoint_laws'],
    'self_comparison':['self_comparison'],
    'quarter_energy':['quarter_pair_total','quarter_pair','quarter_path_total','quarter_closed_total','quarter_closed'],
    'quarter_matrix':['quarter_gram','quarter_gram_apply','quarter_matrix_rows','quarter_form','quarter_action',
                      'quarter_root','quarter_laws','quarter_shift','quarter_trace_laws'],
    'positive_return':['positive_return','positive_return_from_datum','positive_return_model'],
    'reciprocal_columns': ['reciprocal_axis','reciprocal_pair','reciprocal_projectors','reciprocal_deletion',
                           'reciprocal_from_datum','reciprocal_model'],
    'marker_trace': ['transverse_ricci','transverse_gap','transverse_order','transverse_from_datum','transverse_model'],
    'defect_density': ['marker_density','density_from_datum','density_model'],
    'marker_recovery': ['markers_from_datum','marker_model'],
    'defect_frame': ['root_frame','gap_minor','gap_square','energy_bisector'],
    'incidence_product': ['incidence_product','split_comparison'],
    'prime_bisector': ['prime_bisector','bisector_test_from_datum','bisector_test_model'],
    'two_five': ['two_five_laws','diamond_real','split_real','prime_five','powers_apart'],
    'trace_limit': ['trace_closed','exact_approach','line_bound','trace_denominator','unit_shift'],
    'packet_trace': ['packet_disagrees','trace_laws'],
    'interchange': ['norm_path_total','norm_path_unique','cell_path_norm','norm_path_cells'],
    'core': ['core_reading','core_prime','core_channels','core_zero','core_divisor','core_laws'],
    'families': ['family_criterion'],
    'datum': ['from_datum'],
    'model': ['model'],
}


def locations(native=False):
    positions = {}
    for chapter in (NATIVE if native else LOCAL):
        source = (ROOT/(chapter+'.lean')).read_text()
        for i,line in enumerate(source.splitlines(),1):
            match = re.match(r'^(theorem|def) (\w+)',line)
            if match:
                n = NS+match[2]
                require(n not in positions,'duplicate declaration')
                positions[n]=(chapter,i,'definition' if match[1]=='def' else 'theorem')
    return positions


def replay_groups(native=False):
    # The signed verifier enumerates the public modular roots independently
    # of which results the RH chapters happen to use.
    modular,_=endpoints()
    require('modular' not in GROUPS,'reserved modular profile')
    return {'modular':modular, **{label:[NS+n for n in names] for label,names in (ARITHMETIC if native else GROUPS).items()}}


def run(base, fd, refresh, native=False,book_only=False):
    src = (base.ROOT/'tools/Audit.lean').read_text()
    old = ALIAS+'hs_response_exists]?'
    require(src.count(old)==1,'unexpected rejection check')
    imports = 'import RHSourceReturn\nimport RHMetricLaws\nimport RHMirrorLaws\nimport RHBisectorLaws\nimport RHRealMinor\nimport RHPencilLaws\nimport RHReversalLaws\nimport RHCycleLaws\nimport RHBoundLaws\nimport RHFrameReturn\nimport RHChartReturn\nimport RHCurvatureReturn\nimport RHAutomorphyReturn\nimport RHProjectorReturn\nimport RHBandReturn\n' + ('' if native else 'import RHReturn\nimport RHPrimeBisector\nimport RHTenPencils\nimport RHRayDiamond\nimport RHCycleDiamond\nimport RHCompactLabel\nimport RHDefectBound\nimport RHDefectOrbit\nimport RHDefectDensity\nimport RHMarkerTrace\nimport RHFactorReturn\nimport RHDefectProjectorReturn\nimport RHReciprocalReturn\nimport RHPositiveReturn\n')
    src = imports+src.replace(old, NS+('native_model' if native else 'model')+']?')
    marker='open Elab Command in\nrun_cmd do'
    tail='  let count ← record input checked'
    end='toJson generated,toJson count]'
    require(all(src.count(s)==1 for s in [marker,tail,end]),'unexpected replay driver')
    src=src.replace(marker,(ROOT/'audit/BookCheck.lean.inc').read_text()+'\n'+marker)
    joint='  let book ← recordBook input checked\n'
    if book_only:
        src=src.split(tail)[0]+joint+'  IO.FS.writeFile "book.json" book.compress\nend ModularAudit\n'
    else:
        src=src.replace(tail,joint+tail).replace(end,'toJson generated,toJson count,book]')
    (base.BUILD/'RHAudit.lean').write_text(src)
    groups=replay_groups(native)
    (base.BUILD/'roots').write_text('\n'.join([*groups['modular'],*locations(native)]))
    (base.BUILD/'groups').write_text('\n'.join(
        ' '.join([label,*names]) for label,names in groups.items()))
    cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','RHAudit.lean'])
    require(base.guard.supervise(cmd,fd)==0,'kernel replay failed')
    if not book_only:
        inspect_saved(base, (base.BUILD/'audit.json').read_bytes(), refresh, native=native)

def return_inputs():
    return [ALIAS+n for n in ('ls_grid_of','ls_repeat_of_datum','pure_back_flip','pure_back_transport')]


def projection_paths(args,applications,ledger):
    addresses,used=ledger
    # Recreate the pairing tree from the signed proof order, independently
    # of Lean's index-to-projection calculation. A lone node passes through.
    paths=['']*len(args)
    groups=[[i] for i in range(len(args))]
    while len(groups)>1:
        nxt=[]
        for i in range(0,len(groups)-1,2):
            for j in groups[i]:paths[j]='0'+paths[j]
            for j in groups[i+1]:paths[j]='1'+paths[j]
            nxt.append(groups[i]+groups[i+1])
        if len(groups)%2:nxt.append(groups[-1])
        groups=nxt
    require(addresses==[[name,bits] for name,bits in zip(args,paths)],
            'incorrect projection path')
    require(len(used)==len(applications) and set(used)==applications.keys(),
            'mismatched projected proof inputs')
    output=['position\ttheorem\tpath_from_root\tused_for_application']
    for i,(name,path) in enumerate(addresses,1):
        output.append(f'{i}\t{name.removeprefix(ALIAS)}\t{path}\t{int(name in applications)}')
    return '\n'.join(output)+'\n'


def applications(book,args):
    size,levels,items,slots,certificates,projections=book
    require(certificates==['ModularAudit.'+s for s in
            ('AllStatements OnOneFrame FromRoster SameModel ReadWhole AppliedAgain ProjectedReturn '
             'ProjectedRead Returned ReadReturned Extended ReadBoth ReplayBook').split()],
            'incomplete book return')
    table=len(slots)-1
    walk=table-1
    require(slots[table]==['Table K F','forall'] and slots[walk]==['Walk M H o','forall'] and
            slots[walk-1]==['frame_walk','forall'],
            'missing derived lattice identification')
    names='X Q e o f M D P i H K L Y R a b c F'.split()
    start=len(names)
    heads=('Spine datum rw_marked DistinctAxis rax_solution Origin Turn RootMotion other pmx_map '
           'other rw_step forall forall hs_shared hs_ongoing ProbeReturn NativeLaws dc_marked '
           'ls_marked sgl_frame cpx_base sx_quiet Bridge other forall Presented Drawing Anchor '
           'Mobile ReciprocalPanel Panel PencilMoves Reflection Projection Thin Origin ProbeLaws AxisReturn HeightReturn EulerLaws '
           'Incidence Movements Planar Step Abelian Start DualTests MotionSketch MotionCore DistinctAxis '
           'ExchangeAxes Homogeneous Contact PlaneData Datum ReturnsAt OrbitSource ProbeFrame IntrinsicChart forall').split()
    require([n for n,h in slots[:start]]==names and
            [h.split('.')[-1] for n,h in slots[start:walk]]==heads and
            [n for n,h in slots[59:78]]==['chart.'+str(i) for i in range(19)],'changed frame')
    special=dict(items)
    require(size==len(args) and len(items)==len(special)>0 and special.keys()<=args.keys(),
            'wrong joint inventory')
    descriptions={walk-1:'frame_walk',18:'Spine R a b c',23:'Origin Q o',26:'H e i',28:'M o e',30:'compact table',
                  31:'partner table',42:'D f e',43:'contact symmetry',54:'Origin R c'}
    out=['theorem\tfixed_parameters\tsupplied_propositions\tremaining_parameters\tremaining_propositions']
    stats={'kernel_certificates':len(certificates),'joint_statements':size,'universe_parameters':levels,'specialized_statements':len(items),
           'projected_statements':len(projections[0]),'chart_propositions':0,'chart_applications':0,
           'supplied_propositions':0,'datum_applications':0,'fully_applied':0,
           'specialized_without_proposition_binders':0,'remaining_proposition_binders':0}
    def fmt(items):
        return ','.join(items) or '-'
    partial_datum=set()
    for n,bs in sorted(args.items()):
        fixed,used,mapped=special.get(n,([],[],[]))
        require(fixed==sorted(set(fixed)) and len(mapped)==len(fixed)==len(set(mapped)) and
                all(0<=i<len(bs) for i in fixed) and all(0<=j<len(slots) for j in mapped),
                'invalid binder correspondence')
        applied=dict(zip(fixed,mapped))
        require(all(bs[i][1]==(start<=j<walk) and bs[i][2]==slots[j][1] for i,j in applied.items()) and
                sorted(used)==[[i,j-start] for i,j in applied.items() if start<=j<walk] and
                ((walk in mapped)==(walk-1 in mapped)) and
                ((table in mapped)==bool(set(mapped)&set(range(73,78)))) and
                bool(used)==(n in special),'incompatible frame specialization')
        chart=set(mapped)&set(range(59,78))
        stats['chart_propositions']+=len(chart)
        stats['chart_applications']+=bool(chart)
        ps,hs,params,left=[],[],[],[]
        for i,(v,prop,head,_) in enumerate(bs):
            if head=='Concise.ContactInput.datum':
                require(applied.get(i)==19 and applied.get(0)==0 and applied.get(1)==1,
                        'missing original datum application')
                stats['datum_applications']+=1
                if len(fixed)<len(bs):partial_datum.add(n)
            prefix=str(i+1)+'.'+v
            if i not in applied:
                if prop:left.append(prefix+' '+head.removeprefix(ALIAS))
                else:params.append(prefix)
            else:
                j=applied[i]
                if prop:hs.append(prefix+'='+descriptions.get(j,heads[j-start]))
                else:ps.append(prefix+'='+(slots[j][0] if j in (walk,table) else names[j]))
        if used:
            stats['fully_applied']+=int(not params and not left)
            stats['specialized_without_proposition_binders']+=int(not left)
        stats['remaining_proposition_binders']+=len(left)
        stats['supplied_propositions']+=len(used)
        out.append('\t'.join([n.removeprefix(ALIAS),fmt(ps),fmt(hs),fmt(params),fmt(left)]))
    require(partial_datum==set(return_inputs()),'unaccounted datum condition')
    stats['datum_with_additional_conditions']=len(partial_datum)
    for key in ['probe_pin','axis_return','height_return','height_from_datum','euler_laws','euler_from_datum','axis_frame','axis_recover','axis_turns','turns_at',
                'shell_laws','shell_limit','shared_frame','value_laws','frame_laws','frames_from_datum',
                'area_from_datum','height_presentation_from_datum','height_presentation_closure',
                'chart_return_from_datum','chart_laws','area_selection','density_from_datum','transverse_from_datum','transverse_laws',
                'marker_factor_laws','marker_factor_from_datum','defect_projector_laws','defect_projector_from_datum',
                'interval_laws','interval_from_datum','product_adjoint_laws','quarter_laws','quarter_trace_laws',
                'positive_return','positive_return_from_datum',
                'reciprocal_laws','reciprocal_from_datum','deletion_operator_laws','deletion_operator_from_datum',
                'curvature_laws','ricci_from_datum','curvature_from_datum','curvature_closure',
                'transport_laws','automorphy_laws','automorphy_from_datum',
                'gram_laws','gram_from_datum','center_laws','projector_laws','projector_from_datum',
                'index_laws','operator_laws','operator_from_datum',
                'grid_laws','grid_size_laws','tensor_laws','band_sum_laws','band_laws','band_from_datum',
                'joined_returns','reading_laws','native_laws','frame_interchange','probe_return','probe_total',
                'registers_of_ongoing','turn_exists','turns_from_datum','forced_turns','spectral_laws','composite_laws',
                'metric_laws','mirror_laws','projection_laws','projection_from_datum','projective_laws','projective_from_datum',
                'complement_laws','pencil_laws','pencils_from_datum','reversal_laws','reversal_from_datum','mirror_examples','ten_pencils','ten_from_datum',
                'cycle_laws','cycles_from_datum','insertion_examples','bound_laws','bounds_from_datum',
                'ray_diamond','ray_from_datum','cycle_diamond','insertion_from_datum','label_laws','label_from_datum',
                'defect_bound','bound_examples','defect_bound_from_datum','bisector_laws','bisectors_from_datum','prime_bisector','bisector_test_from_datum',
                'prime_minima','minima_from_datum','marker_laws','markers_from_datum','deletion_laws','contact_laws','read_laws','two_five_laws','frame_chart','chart_records','frame_walk','trace_laws','first_trace','first_packet','local_laws','local_witness','core_laws']:
        name=NS+key
        if name in args:
            require(name in special and all(not b[1] or i in special[name][0]
                    for i,b in enumerate(args[name])),'incomplete application '+key)
    return stats,'\n'.join(out)+'\n',projection_paths(args,special,projections)


def analyze(data, prior, native=False):
    rows,proofs,runs,recursors,recordings,book=data
    roots=locations(native)
    groups=replay_groups(native)
    edges={n:set(ds) for n,_,_,ds,_ in rows}
    kinds={n:k for n,k,*_ in rows}
    args={n:a for n,a,_ in proofs}
    original={r[0]:r for r in prior[0]}
    height=height_data()
    require(height.isdisjoint(original) and height.isdisjoint(roots) and height<=edges.keys(),
            'incomplete or overlapping height inventory')
    require(original.keys()<=edges.keys(),'missing signed declaration')
    require(set(groups['modular'])<=original.keys() and not original.keys() & roots.keys(),
            'invalid modular roots')
    require(len(rows)==len(edges) and all(refs<=edges.keys() for refs in edges.values()),'missing dependency')
    require(all(set(type_refs)<=edges[n] for n,_,_,_,type_refs in rows),'incomplete type dependencies')
    require(all(k in {'definition','inductive','constructor','recursor','theorem'} for k in kinds.values()),
            'uncertified declaration kind')
    require(not any(n.startswith(('sorryAx','Mathlib','Classical.choice','Quot.','propext','Drk')) for n in edges),
            'excluded constant')
    require(set(args)=={n for n,k in kinds.items() if k=='theorem'} and
            len(args)==len(proofs)==recordings,'incomplete recording')
    require(roots.keys()<=edges.keys(),'entry points')
    require(all(kinds[n]==kind for n,(_,_,kind) in roots.items()),'source mismatch')
    matchers={} if native else {NS+'line_at.match_1':NS+'Critical',
        NS+'contact_tables.match_1':ALIAS+'ac_compact',NS+'contact_tables.match_2':ALIAS+'ac_partner'}
    matchers.update({NS+'origin_test.match_1':NS+'ChartPart',
                     NS+'rank_embed.match_1':ALIAS+'hp_minor',
                     NS+'chart_moving_loss.match_1':'Exists.casesOn'})
    for name,pattern in matchers.items():
        require(kinds.get(name)=='definition' and pattern in edges[name] and
                {n for n,ds in edges.items() if name in ds}=={name.rsplit('.',1)[0]},
                'incorrect generated matcher '+name)
    for n,k,s,ds,ts in rows:
        if n in original:
            prev=original[n]
            require(k==prev[1] and s==prev[2] and ds==prev[3] and ts==prev[4], 'changed dependency '+n)
        else:
            require(n in roots or n in height or n in matchers,'unrecognized supplier '+n)

    # Compare binder sorts, head constants, binder dependencies and final
    # result dependencies independently of the printed theorem statements.
    proof_rows={r[0]:r for r in proofs}
    require(len(prior[1])==prior[4] and all(proof_rows.get(r[0])==r for r in prior[1]),
            'changed signed theorem analysis')
    require(recordings==prior[4]+len(height & args.keys())+sum(k=='theorem' for _,_,k in roots.values()),
            'wrong combined theorem count')
    modular=dependency_closure(edges,groups['modular'])
    extension=dependency_closure(edges,roots)
    require(modular==original.keys(),'modular closure differs from checkpoint')
    require(modular | extension == edges.keys(),'entry points')
    supplemental=modular-extension

    by_name=lambda n: dependency_closure(edges,[NS+n])
    native_roots={n for n,(chapter,_,_) in roots.items() if chapter in NATIVE}
    independent=dependency_closure(edges,native_roots)
    native_matchers={n for n in matchers if n.rsplit('.',1)[0] in native_roots}
    require(native_matchers<=independent<=native_roots | modular | height | native_matchers,'arithmetic uses a spectral declaration')
    require(dependency_closure(edges,HEIGHT_ROOTS)-original.keys()==height and
            height<=by_name('height_return'),'historical proof closure changed')
    require(HEIGHT_ROOTS | {NS+'height_plus',ALIAS+'rd_height_iff',ALIAS+'rd_terminal_iff',
            ALIAS+'hs_compact_projective',ALIAS+'hs_mates',STATE+'datum_returns_at'} <=
            by_name('height_compact'),'missing height or compact reconstruction')
    require({STATE+'power_return_iff',NS+'height_plus',ALIAS+'rd_height_iff',ALIAS+'rd_terminal_iff'} <=
            edges[NS+'height_index'],'missing exponent comparison')
    require({NS+'exchange_disagrees',NS+'exchange_axis',NS+'exchange_reject'} <=
            by_name('exchange_model') and not args[NS+'exchange_model'],'incomplete exchange example')
    allowed=set(NATIVE)
    for chapter in NATIVE:
        imports=re.findall(r'^import (\w+)',(ROOT/(chapter+'.lean')).read_text(),re.M)
        require(all(not m.startswith('RH') or m in allowed for m in imports),
                'spectral import in '+chapter)
    require([p[2] for p in args[NS+'native_from_datum'] if p[1]]==['Concise.ContactInput.datum']
            and len(args[NS+'native_from_datum'])==3,'unexpected native datum requirement')
    require(not args[NS+'native_model'],'native model has a premise')
    mirror=by_name('mirror_from_datum')
    require([p[2] for p in args[NS+'mirror_from_datum'] if p[1]]==['Concise.ContactInput.datum']
            and len(args[NS+'mirror_from_datum'])==3 and NS+'native_model' not in mirror and
            {NS+x for x in ('mirror_laws','mirror_distance','mirror_scaled','mirror_unit',
             'transpose_real','transpose_ratio','pair_outputs','plane_gap','compact_axis')} |
            {ALIAS+'hs_match_twice',ALIAS+'hs_member_write'} <= mirror,
            'incomplete mirror proof')
    require({NS+'RadialGram'} <= edges[NS+'EqualDistances'] and
            ALIAS+'hs_match' in edges[NS+'SymmetricRead'] and not
            ({ALIAS+'am_star',ALIAS+'ap_value',NS+'EqualDistances'} & by_name('SymmetricRead'))
            and not ({ALIAS+'am_star',NS+'SymmetricRead'} & edges[NS+'EqualDistances']),
            'circular mirror observation')
    metric=by_name('metric_from_datum')
    require([p[2] for p in args[NS+'metric_from_datum'] if p[1]]==['Concise.ContactInput.datum']
            and len(args[NS+'metric_from_datum'])==3 and NS+'native_model' not in metric and
            {NS+x for x in ('metric_laws','measured_pair','measured_star','measured_action',
             'compact_axis','compact_diagonal','radial_return','dual_read_iff','dual_spread',
             'measured_minor','plane_distance')} | {ALIAS+'hs_member_write'} <= metric,
            'incomplete metric recovery')
    require(NS+'RealTrace' in edges[NS+'MeasuredPair'] and ALIAS+'ap_value' not in
            edges[NS+'MeasuredPair'],'pairing used directly in polarization')
    require(not by_name('native_iff') & {ALIAS+'hs_response_exists',ALIAS+'hs_separated_entry',
            NS+'native_model',ALIAS+'hs_model_base'},'native arithmetic depends on example')
    require({NS+x for x in ('Phase','Generated','phase_unit','phase_lattice','gaussian_span',
            'gaussian_change','gaussian_coordinates','norm_squares','four_units','first_atom',
            'prime_iff_atom','first_prime_node','denominator_class','denominator_total',
            'Readback','NativeLaws','node_equations','positive_gap',
            'Interchange','RootMotion','Visit','Walk','OrbitLaws','root_exists','root_period',
            'visit_unit','frame_cases','walk_lattice','root_selected','outside_lattice','orbit_laws',
            'ImageLaws','root_stabilizer','walk_images','image_order','image_full','image_associate',
            'ImmediateImage','image_prime','prime_motion','Matches','Clears','clearing_divides',
            'clears_iff','point_prime','point_class','image_realization',
            'Smaller','count_descent','whole_round','square_small','small_sum','gaussian_division',
            'euclidean_generator','common_greatest','prime_alternative','prime_divides_product',
            'prime_product_iff','reduce_presentation','node_iff_clear','prime_point_iff',
            'MotionTest','motion_test_iff','walk_euclidean','EuclideanLaws','NumberLaws',
            'number_layers','visit_counts','walk_whole','whole_fixed','count_cone','proper_layers',
            'FactorLaws','factor_laws','factor_class','factor_unique','factor_exists','order_mul',
            'LevelLaws','depth_laws','grade_unique','grade_change','grade_mul','finite_incoming',
            'ReadingLaws','reading_laws','edge_return','edge_norm_unique','prime_returns',
            'first_direction','normalized_returns','cell_gain','order_star','grade_star',
            'OrientationLaws','orientation_laws')} <= by_name('native_from_datum'),
            'incomplete native proof')
    require({ALIAS+'hs_exact_criterion', ALIAS+'hs_member_read', ALIAS+'hs_shared_recover',
             NS+'native_from_datum'} <= by_name('native_iff'),'missing inverse direction')
    require({ALIAS+'hs_response_exists',ALIAS+'hs_later',ALIAS+'hs_member_write',
             ALIAS+'hs_course_exact',NS+'native_history'} <= by_name('native_model'),
            'native model misses readback')
    require(not by_name('Generated') & {NS+x for x in ('Turn','Gaussian','Whole','LatticeUnit',
            'NormAt','PrimeEquation','Atom','Node','NativeLaws')},'generation assumes its target')
    # Only signed contact relations and elementary logical connectives may
    # occur in the motion test. The two closures quantify over predicates.
    for name,allowed in {
        'Interchange':{'And','Not','Exists','Concise.NativeIncidenceDiagram.LocalBook.SameRow',
                       ALIAS+'pmv_pair'},
        'RootMotion':{'And','Exists',ALIAS+'pmv_pair',NS+'Interchange'},
        'Walk':set(), 'Visit':set(), 'Inside':set(),
        'Advance':{'Or','And','Not','Exists'},
        'MotionTest':{'And','Or','Exists',ALIAS+'pmv_pair',NS+'Inside',NS+'Moved',NS+'StrictPart'},
        'CoverImage':{'And','Or',NS+'StrictPart',ALIAS+'pmv_pair',NS+'Moved',NS+'Inside'},
        'CoverStep':{'Exists','And',ALIAS+'pmv_pair',NS+'Moved',NS+'CoverImage'},
        'FullMark':{'Exists','And',ALIAS+'pmv_pair',NS+'Moved',NS+'Inside'},
        'SameImage':{'Exists','And',ALIAS+'pmv_pair',NS+'Moved',NS+'Inside'},
        'Depth':{NS+'CoverStep',NS+'FullMark'},
        'FiniteImages':{'False','Or','Not','Iff',NS+'SameImage'},
        'Moved':{'Exists','And'},
        'StrictPart':{'And','Not',NS+'Inside'},
        'ImmediateImage':{'And','Not','Exists',ALIAS+'pmv_pair',NS+'Inside',NS+'Moved',NS+'StrictPart'},
        'Matches':{'Iff',ALIAS+'pmv_pair'},
        'Clears':{'And','Exists',ALIAS+'pmv_pair',NS+'Matches'},
    }.items():
        require(edges[NS+name]==allowed,'unexpected motion dependencies for '+name)
    # The contact theorem uses arithmetic in its proof only. Inspect its
    # statement separately, including all definitions used to express it.
    contact=NS+'contact_example'
    ctype=next(set(ts) for n,_,_,_,ts in rows if n==contact)
    require(ctype=={'Exists','And','Concise.ContactInput.datum',ALIAS+'pmx_map',ALIAS+'rw_step',
                    NS+'RootMotion',NS+'ImmediateImage',NS+'Clears',NS+'Walk'},
            'unexpected contact statement')
    ptype=next(set(ts) for n,_,_,_,ts in rows if n==NS+'contact_product')
    require(ptype==ctype|{'Iff',NS+'MotionTest'}, 'unexpected motion product statement')
    scope=dependency_closure(edges,ptype)
    require(not scope & {NS+'Gaussian',NS+'Node',NS+'PrimeEquation',NS+'Atom',ALIAS+'am_mul',
                         ALIAS+'am_star',ALIAS+'ap_value',
                         'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'},
            'arithmetic in contact test')
    require(NS+'native_from_datum' in by_name('contact_example') and
            not by_name('contact_example') & {NS+'native_model',ALIAS+'hs_response_exists'},
            'contact result bypassed general proof')
    require({ALIAS+'hs_two_turns',ALIAS+'hs_selected_both',NS+'root_data',
            NS+'orientation_laws',ALIAS+'hs_member_write'} <= by_name('turns_from_datum'),
            'missing two-orientation classification')
    require({NS+n for n in ('grid_bound','grid_search','count_scan','factor_size','divisibility_cases',
            'euclidean_generator','prime_or_split','prime_factor','prime_induction','count_descent')}
            <= by_name('factor_exists'),'incomplete constructive factor search')
    require(not by_name('OrderAt') & {NS+'Factorization',NS+'Bump',NS+'PrimeEquation'} and
            not by_name('Factorization') & {NS+'OrderAt',NS+'FactorLaws',NS+'Grid'},
            'factorization and removal definitions must be independent')
    require(not by_name('factor_exists') & {NS+n for n in ('OrderAt','order_unique','factor_unique',
            'prime_divides_product','FactorLaws')},'factor existence uses uniqueness')
    require({NS+n for n in ('order_unique','prime_divides_product','factor_iff_order',
            'order_change','prime_change')} <= by_name('factor_unique'),'incomplete factor uniqueness')
    require({NS+n for n in ('orientation_laws','factor_unique','factor_class','same_orders',
            'prime_induction','order_mul','order_cancel','factor_exists')} <= by_name('factors_from_datum')
            and ALIAS+'hs_member_write' in by_name('factors_from_datum'),
            'incomplete factorization record')
    level_type=next(set(ts) for n,_,_,_,ts in rows if n==NS+'levels_from_datum')
    require(level_type=={'Exists','And','Concise.ContactInput.datum',ALIAS+'pmx_map',ALIAS+'rw_step',
            NS+'RootMotion',NS+'LevelLaws',NS+'Walk',NS+'Advance'},'unexpected level statement')
    require(not dependency_closure(edges,level_type) & {NS+'Grade',NS+'Gaussian',NS+'PrimeEquation',
            NS+'Divides',ALIAS+'am_mul',ALIAS+'rc_count',ALIAS+'am_star',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'},
            'arithmetic in level statement')
    require({NS+n for n in ('prime_induction','prime_divides_product','grade_total','grade_strip',
            'grade_unique','image_cover','depth_iff','advance_step','cover_induction',
            'finite_prime_support','cofactor_class','finite_parents','finite_incoming','level_laws')}
            <= by_name('levels_from_datum'),'incomplete walk depth proof')
    require(not by_name('Grade') & {NS+'Depth',NS+'CoverStep',NS+'FiniteImages',NS+'LevelLaws'},
            'prime count assumes depth')
    require({NS+'grade_strip',NS+'prime_divides_product'} <= by_name('grade_unique'),
            'grade uniqueness bypasses prime removal')
    # Raw cells name neither the prime nor its adjoint, inverse or norm.
    require(edges[NS+'CellRatio']=={'Exists','And',ALIAS+'ap_value',ALIAS+'am_mul'},
            'extra input in cell ratio')
    ratios=by_name('two_ratios')
    require({ALIAS+'hs_match_ambiguity',ALIAS+'hs_single_diagonal',NS+'step_mixed',
            NS+'inverse_mixed',NS+'three_nonunit',NS+'mixed_ratio',NS+'mixed_inverse'} <= ratios,
            'missing comparison recovery')
    require(not ratios & {NS+'PrimeEquation',NS+'CoverStep',NS+'Direction',NS+'EdgeReturn',
            NS+'ball_read'},'primeness or ball reading in reciprocal recovery')
    ball=by_name('ball_read')
    require({ALIAS+'rball_cross',ALIAS+'rball_factor',ALIAS+'hs_match_ambiguity'} <= ball and
            not ball & {NS+'Gaussian',NS+'CoverStep'},'ball comparison recovery')
    # The square-root theorem is also available indirectly from the geometry.
    # Check the direct use so a missing normalization step cannot go unnoticed.
    require(ALIAS+'rr_root' in edges[NS+'normalize'] and
            {NS+'normalize',NS+'unit_central_both'} <= edges[NS+'direction_unique'],
            'missing positive normalization')
    require({NS+x for x in ('image_cover','prime_star','two_ratios','cell_gain','factor_size',
            'first_square_turn','outside_lattice','edge_norm_unique','reading_laws')} |
            {ALIAS+'hs_member_write'} <= by_name('readings_from_datum'),'incomplete cell record')
    # Check the direct two-orientation result before counting or table selection.
    early=by_name('forced_turns')
    require({ALIAS+'op_prior',ALIAS+'rw_comparison',ALIAS+'an_quarter',ALIAS+'rr_square_split',
            NS+'root_iff_turn',NS+'interchange_iff',NS+'root_period'} <= early,
            'missing direct turn proof')
    require(not early & {ALIAS+'rc_count', NS+'Whole', NS+'Gaussian', NS+'LatticeUnit',
            ALIAS+'hs_two_turns','Concise.NativeIncidenceDiagram.LocalBook.Profile.TableSelected'}
            and not any(n=='Nat' or n.startswith('Nat.') for n in early),
            'count or period filter in direct turn proof')
    turn_type=next(set(ts) for n,_,_,_,ts in rows if n==NS+'forced_turns')
    require(not dependency_closure(edges,turn_type) & {ALIAS+'am_mul',NS+'Turn',ALIAS+'am_star',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'},
            'arithmetic in direct turn statement')
    for name in ('numbers_from_datum','contact_product','turns_from_datum','factors_from_datum',
                 'forced_turns','levels_from_datum','readings_from_datum','probe_from_datum',
                 'axis_from_datum','height_from_datum','euler_from_datum','registers_from_datum','projection_from_datum','projective_from_datum'):
        require([p[2] for p in args[NS+name] if p[1]]==['Concise.ContactInput.datum']
                and len(args[NS+name])==3,'unexpected arithmetic inputs for '+name)
    for name in ('numbers_from_datum','native_from_datum','contact_product','turns_from_datum',
                 'factors_from_datum','levels_from_datum','readings_from_datum'):
        deps=by_name(name)
        require(not any(n=='Nat' or n.startswith('Nat.') for n in deps),
                'external Nat in universal proof '+name)
        require({ALIAS+'rc_induct',ALIAS+'am_mul',NS+'whole_neg',NS+'count_add',
                NS+'count_mul',NS+'norm_squares',NS+'walk_lattice',NS+'gaussian_division',
                NS+'number_layers',NS+'prime_product_iff',NS+'prime_point_iff'} <= deps,
                'missing arithmetic suppliers for '+name)
    require(not by_name('EulerData') & {NS+x for x in ('Factorization','OrderAt','Represents',
            'SameImage','CoverStep','PrimeSupport','Bump','EulerLaws','AddCounts')},
            'composite supplied in count data')
    require({NS+'insert_power',NS+'order_preserved',NS+'order_raise',ALIAS+'rc_induct'} <=
            by_name('euler_realize') and not by_name('euler_realize') &
            {NS+'factor_exists',NS+'factor_euler',NS+'same_orders',NS+'factor_class'},
            'missing independent product construction')
    require({NS+x for x in ('factor_euler','euler_iff','euler_realize','finite_prime_support',
            'order_associate','order_divides','euler_class','factor_class','same_image_iff',
            'euler_multiply','order_mul','prime_parents','prime_parents_norm','prime_norm_fibre',
            'norm_orders','norm_grade','euler_laws')} <=
            by_name('euler_from_datum') and not any(n=='Nat' or n.startswith('Nat.')
            for n in by_name('euler_from_datum')),'missing count correspondence')
    for name in ('visit_counts','walk_whole'):
        require(not by_name(name) & {NS+'Gaussian', NS+'walk_lattice', NS+'LatticeUnit',
                NS+'PrimeEquation'},'simpler walk depends on lattice')
    require(NS+'Whole' not in by_name('visit_counts'),'count walk depends on signed counts')
    require(not by_name('NativeLaws') & {'Concise.ContactInput.datum',ALIAS+'rax_solution',
            ALIAS+'hs_shared',ALIAS+'hs_ongoing'},'assumed solution in arithmetic')
    for name,expected in {
        'probe_pin':['ProbeLaws'],
        'turns_at':['rw_marked','DistinctAxis'],
        'height_return':['hs_ongoing','Origin'],
        'euler_realize':['rw_marked','DistinctAxis','Turn','EulerData'],
        'euler_iff':['rw_marked','DistinctAxis','Turn'],
        'euler_laws':['rw_marked','DistinctAxis','Turn','RootMotion'],
        'height_index':['rw_marked','DistinctAxis','DualTests','IntrinsicSum','IntrinsicSum'],
        'axis_frame':['AxisReturn'],
        'axis_recover':['AxisReturn'],
        'axis_turns':['AxisReturn'],
        'axis_return':['rw_marked','DistinctAxis','forall','forall','rax_solution'],
        'labels_return':['forall','ProbeLaws','Bridge','KeepsLabels','KeepsLabels','other','other'],
        'probe_recover':['ProbeReturn'],
        'registers_of_ongoing':['hs_ongoing'],
        'joined_returns':['hs_ongoing'],
        'registers_read':['Registers'],
        'model_book':['other','AtSolution'],
        'book_read':['Book'],
        'frame_walk':['rw_marked','DistinctAxis','Turn','RootMotion'],
        'book_return':['AtSolution','Book'],
        'chart_records':['hs_ongoing','Presented'],
        'chart_compare':['Presented','Agree'],
        'chart_factor':['Start'],
        'frame_chart':['Presented'],
        'residual_gram':['rw_marked','Aligned','Aligned','Not'],
        'hs_projection':['rw_marked','hs_read','hs_pair'],
        'polar_sides':['rw_marked','Aligned','Aligned','Aligned','Aligned'],
        'compact_incident_point':['rw_marked','Aligned'],
        'polar_minimum':['rw_marked','DistinctAxis','hs_read'],
        'polar_least_iff':['rw_marked','DistinctAxis','hs_read'],
        'projection_laws':['rw_marked','DistinctAxis'],
        'projection_from_datum':['datum'],
        'polar_row_iff':['rw_marked','Aligned','Aligned'],
        'join_ray_iff':['rw_marked','hp_polar','hp_polar'],
        'join_pole':['rw_marked','hp_polar'],
        'join_of_span':['rw_marked','hp_axes','hp_axes','hp_axes','hp_axes','forall'],
        'join_line_iff':['rw_marked']+['hp_coords']*8+['SameJoin','SameJoin'],
        'side_vertex':['rw_marked']+['hs_pair']*6,
        'side_ratio':['rw_marked']+['hp_exterior']*3,
        'volume_motion':['rw_marked','hs_preserves','hs_defined'],
        'volume_classification':['rw_marked','DistinctAxis','AlternatingVolume'],
        'unit_volume_iff':['rw_marked','DistinctAxis','AlternatingVolume'],
        'volume_pole':['rw_marked','DistinctAxis','AlternatingVolume','hp_polar'],
        'volume_spread':['rw_marked','DistinctAxis','AlternatingVolume','AlternatingVolume',
            'Not','Not']+['hp_coords']*4+['VolumePole','VolumePole'],
        'volume_gram':['rw_marked','DistinctAxis','AlternatingVolume']+['hp_coords']*3,
        'projective_laws':['rw_marked','DistinctAxis'],
        'projective_from_datum':['datum'],
        'compact_column_iff':['rw_marked','hs_read'],
        'real_quadrance':['rw_marked']+['am_star']*4+['hs_pair']*2+['am_mul','hs_read','hp_minor','am_mul'],
        'exchanged_minor':['rw_marked','hp_minor','hp_minor']+['am_mul']*6+['IntrinsicSum']*2+['am_mul'],
        'incidence_columns':['rw_marked','SamePolar','SamePolar'],
        'incidence_minor':['rw_marked','hs_read'],
        'bisector_total':['rw_marked']+['Aligned']*3,
        'bisector_iff':['rw_marked','DistinctAxis','hs_read','hs_read'],
        'bisector_gap':['rw_marked','hs_read','hs_read','IntrinsicSum'],
        'bisector_scale':['rw_marked','BisectorValue']+['am_mul']*6+['NormAt']*3+['am_mul']*3,
        'bisector_projective':['rw_marked']+['Aligned']*6+['SamePolar']*3,
        'bisector_image':['rw_marked','hs_preserves','hs_defined','other','other','Aligned'],
        'bisector_laws':['rw_marked','DistinctAxis'],
        'bisectors_from_datum':['datum'],
        'observed_continue':['ObservedPair'],
        'observed_read':['hs_member'],
        'reapply':['forall'],
        'refold':['forall'],
        'fold_after':['FoldDepth','hs_course','hs_member'],
        'roster_return':['forall','Book'],
        'roster_read':['ReturnedRoster'],
        'return_read':['Book'],
        'return_replay':['Book'],
        'turn_exists':['rw_marked'],
        'root_exists':['rw_marked'],
        'frame_cases':['rw_marked','DistinctAxis'],
        'root_selected':['rw_marked','DistinctAxis','forall','forall','pmv_pair'],
        'outside_lattice':['rw_marked','Turn','forall','forall'],
        'orbit_laws':['rw_marked','DistinctAxis','forall','forall'],
        'contact_example':['datum'],
        'prime_motion':['rw_marked','DistinctAxis','Turn','forall'],
        'image_realization':['rw_marked','DistinctAxis','Turn','forall'],
        'point_prime':['rw_marked','DistinctAxis','Turn','forall','Node'],
        'walk_images':['rw_marked','DistinctAxis','Turn','RootMotion'],
        'orientation_laws':['rw_marked','DistinctAxis','forall','forall'],
        'number_layers':['rw_marked','DistinctAxis','Turn','RootMotion'],
        'visit_counts':['rw_marked','DistinctAxis','RootMotion'],
        'walk_whole':['rw_marked','DistinctAxis','RootMotion'],
        'whole_fixed':['rw_marked','DistinctAxis','Turn'],
        'count_cone':['rw_marked','DistinctAxis','Turn'],
        'walk_euclidean':['rw_marked','DistinctAxis','Turn','RootMotion'],
        'euclidean_generator':['rw_marked','DistinctAxis','Turn','Gaussian','Gaussian'],
        'prime_product_iff':['rw_marked','DistinctAxis','Turn'],
        'node_iff_clear':['rw_marked','DistinctAxis','Turn','forall','rball'],
        'prime_point_iff':['rw_marked','DistinctAxis','Turn','forall','rball'],
        'grade_total':['rw_marked','DistinctAxis','Turn','Gaussian','Not'],
        'grade_unique':['rw_marked','DistinctAxis','Turn','Grade','Grade'],
        'reading_laws':['rw_marked','DistinctAxis','Turn','RootMotion','forall','forall'],
        'normalize':['rw_marked','DistinctAxis','Aligned','Not','NormAt'],
        'direction_unique':['rw_marked','DistinctAxis','forall','forall','Not','NormAt'],
        'first_direction':['rw_marked','DistinctAxis','Turn','forall','forall'],
        'depth_laws':['rw_marked','DistinctAxis','Turn','RootMotion'],
        'finite_parents':['rw_marked','DistinctAxis','Turn','Gaussian','Not'],
        'factor_laws':['rw_marked','DistinctAxis','Turn'],
        'factor_exists':['rw_marked','DistinctAxis','Turn','Gaussian','Not'],
        'factor_unique':['rw_marked','DistinctAxis','Turn','Turn','Factorization','Factorization'],
        'factor_class':['rw_marked','DistinctAxis','Turn','Turn','Factorization','Factorization'],
        'lattice_laws':['rw_marked','DistinctAxis','Turn'],
        'phase_lattice':['rw_marked','Turn','forall','forall'],
        'first_prime_node':['rw_marked','Turn','forall','forall'],
        'native_laws':['rw_marked','DistinctAxis','forall','forall'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected premises for '+name)
    if not native:
        for name,expected in {
            'energy_marker':['rw_marked','ro_positive','IntrinsicSum','hs_read','DefectScale'],
            'split_markers':['rw_marked','DistinctAxis','ro_positive','IntrinsicSum','DefectMinimum'],
            'marker_orbit':['rw_marked','DistinctAxis','forall','forall','EnergyMarker','EnergyMarker'],
            'marker_laws':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'markers_from_datum':['datum'],
            'marker_model':[],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected marker premises for '+name)
        for name,needed in {
            'energy_marker':['defect_half','scale_live','inverse_positive','shell_equations'],
            'split_markers':['energy_marker'],
            'marker_orbit':['shell_orbit','raw_scale','compact_entries','partner_entries'],
            'marker_laws':['prime_minima','shell_tolerance','split_markers','marker_orbit'],
            'markers_from_datum':['marker_laws','turn_exists'],
            'marker_model':['markers_from_datum'],
        }.items():
            require({NS+s for s in needed} <= edges[NS+name],'missing marker proof for '+name)
        require(len(args[NS+'markers_from_datum'])==3 and not args[NS+'marker_model'] and
                ALIAS+'hs_member_rule' in edges[NS+'markers_from_datum'] and
                ALIAS+'hs_response_exists' in edges[NS+'marker_model'] and
                not by_name('markers_from_datum') & {NS+'Critical',ALIAS+'hs_response_exists','Nat'} and
                not by_name('EnergyMarker') & {'Concise.NativeIncidenceDiagram.LocalBook.Profile.TableAction',NS+'MarkerLaws',NS+'marker_orbit'},
                'bad marker recovery')
        require(len(args[NS+'minima_from_datum'])==3 and
                [p[2] for p in args[NS+'minima_from_datum'] if p[1]]==['Concise.ContactInput.datum']
                and {NS+'prime_minima',NS+'turn_exists',ALIAS+'hs_member_rule'} <= edges[NS+'minima_from_datum']
                and {NS+'two_five',NS+'defect_minimum',NS+'defect_order'} <= edges[NS+'prime_minima'],
                'missing prime minimum recovery')
        for name,expected in {
            'projected_energy':['rw_marked','am_star','Aligned','am_mul','IntrinsicSum'],
            'defect_minimum':['rw_marked','DistinctAxis','IntrinsicSum','ro_real_square','Not'],
            'prime_minima':['rw_marked','DistinctAxis','Turn'],
            'defect_order':['rw_marked','DefectScale','DefectScale'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected projection inputs for '+name)
        require({NS+'projected_energy',NS+'polar_minimum',NS+'defect_normalized'} <=
                edges[NS+'defect_minimum'] and {NS+'hs_decompose',NS+'split_energy',
                NS+'hs_drop_total',NS+'plane_gap'} <= edges[NS+'projected_energy'] and
                {NS+'defect_half',NS+'scale_live'} <= edges[NS+'defect_order'] and not
                by_name('prime_minima') & {NS+'Critical',NS+'PacketRoot',NS+'TraceAgreement',
                NS+'trace_line',NS+'from_datum',NS+'model'},'missing defect projection or order proof')
        for name, expected in {
            'root_frame':['rw_marked','Not','am_mul','am_star','hs_pair','hs_div'],
            'energy_bisector':['rw_marked','IntrinsicSum','ro_positive','ro_positive']+
                ['hs_pair']*2+['hs_div']*2+['hs_read']*2+['DefectScale']*2,
            'incidence_product':['rw_marked','DistinctAxis']+['ro_positive']*2+['am_mul']*2+
                ['am_star']*2+['hs_pair']*2+['hs_div']*2+['DefectScale']*2+['Iff'],
            'root_exchange_iff':['rw_marked','ro_positive','Aligned','am_mul','am_star'],
            'gap_minor':['rw_marked','DefectScale','DefectScale','Aligned','Aligned']+['am_mul']*3,
            'gap_square':['rw_marked','Aligned','Not']+['am_mul']*6,
            'split_comparison':['rw_marked','DistinctAxis','IntrinsicSum','ro_positive','ro_positive'],
            'prime_bisector':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'bisector_test_from_datum':['datum'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected two-defect inputs for '+name)
        require({NS+'defect_order',NS+'bisector_gap',ALIAS+'ro_rise',ALIAS+'ro_quot'} <=
                edges[NS+'energy_bisector'] and NS+'energy_bisector' in edges[NS+'split_comparison']
                and NS+'EnergyBisector' in edges[NS+'PrimeBisector'] and
                {ALIAS+'ro_positive',ALIAS+'hs_div',NS+'BisectorValue',ALIAS+'am_mul'} <=
                edges[NS+'EnergyBisector'],'missing signed energy difference')
        require({NS+'defect_order'} <= edges[NS+'gap_minor'] and
                {NS+'gap_minor',NS+'exchanged_minor',NS+'real_diagonal'} <= edges[NS+'real_gap'] and
                {NS+'real_gap',NS+'gap_square',NS+'real_quadrance'} <= edges[NS+'real_gap_product'] and
                {NS+'hs_norm',ALIAS+'hs_div_exact'} <= edges[NS+'root_frame'] and
                {ALIAS+'aq_quad',ALIAS+'am_cancel'} <= edges[NS+'gap_square'] and
                {NS+'hs_projective',NS+'real_gap_product',NS+'root_frame',NS+'root_exchange_iff',
                 NS+'column_alternatives'} <= edges[NS+'incidence_product'],
                'missing two-defect product')
        require({NS+'polar_row_iff',NS+'polar_of_multiple',ALIAS+'rr_square_split',
                 ALIAS+'ro_proper'} <= edges[NS+'root_exchange_iff'] and
                {NS+'gap_zero_iff',NS+'compact_column_iff'} <= edges[NS+'column_alternatives'] and
                {NS+'incidence_product',NS+'defect_minimum',NS+'bisector_iff'} <=
                edges[NS+'split_comparison'] and {NS+'SamePolar',ALIAS+'hs_read',ALIAS+'am_mul'} <=
                edges[NS+'IncidenceProduct'],'missing exchange or bisector alternative')
        require({NS+'read_laws',NS+'deletion_conjugate',NS+'common_contact_iff',
                 ALIAS+'hs_central_both',NS+'split_comparison'} <= edges[NS+'prime_bisector'] and
                {NS+'IncidenceProduct',NS+'SplitComparison',NS+'CommonContact',NS+'BisectorValue',
                 NS+'DeletionSquare',ALIAS+'hs_central'} <= edges[NS+'PrimeBisector'] and
                len(args[NS+'bisector_test_from_datum'])==3 and not args[NS+'bisector_test_model'] and
                {NS+'bisector_test_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'bisector_test_model'] and
                {NS+'prime_bisector',NS+'bisector_laws',NS+'turn_exists',ALIAS+'hs_member_rule'} <=
                edges[NS+'bisector_test_from_datum'] and not
                by_name('bisector_test_from_datum') & {NS+'Critical',NS+'TraceAgreement',NS+'PacketRoot',
                NS+'trace_line',NS+'model',ALIAS+'hs_response_exists'},'missing joint two-prime return')
        for name, expected in {
            'hit_iff':['rw_marked','DistinctAxis','Aligned'],
            'composite_matches':['rw_marked','DistinctAxis','ro_positive','ro_positive','am_mul',
                'Aligned','Aligned','am_mul','am_mul','am_star','am_star'],
            'norm_hit':['rw_marked','DistinctAxis','Not','am_mul','NormAt','IntrinsicSum'],
            'signed_ten':['rw_marked','DistinctAxis','IntrinsicSum','ro_positive','ro_positive']+
                ['am_mul']*3+['am_star']*2+['am_mul']*4+['EnergyBisector'],
            'two_pencils':['rw_marked','DistinctAxis','IntrinsicSum','EnergyBisector','ro_positive','ro_positive','am_mul',
                'Aligned','Aligned','am_mul','am_mul','am_star','am_star','IncidenceProduct'],
            'ten_pencils':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'ten_from_datum':['datum'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected composite pencil inputs for '+name)
        require({NS+'SignedTen',NS+'PencilHit'} <= edges[NS+'TwoPencils']
                and {NS+'norm_difference',NS+'norm_products',NS+'norm_square_sum',NS+'norm_hit',
                     NS+'twice_scale'} <= edges[NS+'signed_ten']
                and {NS+'PencilHit',NS+'NormAt',NS+'BisectorValue'} <= edges[NS+'SignedTen']
                and {NS+'norm_mul',NS+'norm_diagonal'} <= edges[NS+'norm_products']
                and {NS+'norm_mul',NS+'norm_diagonal'} <= edges[NS+'norm_square_sum']
                and NS+'signed_ten' in edges[NS+'two_pencils']
                and NS+'hit_iff' in edges[NS+'norm_hit'],'missing signed norm product')
        require(NS+'PencilCross' in edges[NS+'PencilHit'] and
                not edges[NS+'PencilHit'] & {ALIAS+'am_star',NS+'SamePolar',NS+'IncidenceProduct'} and
                {NS+'PencilHit',ALIAS+'am_mul'} <= edges[NS+'TwoPencils'] and
                not edges[NS+'TwoPencils'] & {ALIAS+'am_star',NS+'SamePolar',NS+'IncidenceProduct'} and
                NS+'pencil_chart' in edges[NS+'hit_iff'] and NS+'polar_row_iff' in edges[NS+'column_products']
                and {NS+'product_test',NS+'column_products',NS+'hit_iff',ALIAS+'aq_quad'} <=
                edges[NS+'composite_matches'] and NS+'composite_matches' in edges[NS+'two_pencils'],
                'missing two composite readings')
        require({NS+'prime_bisector',NS+'two_pencils'} <= edges[NS+'ten_pencils'] and
                {NS+'TwoPencils',NS+'CommonContact',NS+'PolarMinimum',NS+'DeletionSquare'} <=
                edges[NS+'TenPencils'] and not args[NS+'ten_model'] and
                {NS+'ten_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'ten_model'] and
                {NS+'ten_pencils',NS+'pencil_laws',ALIAS+'hs_member_rule'} <= edges[NS+'ten_from_datum']
                and not by_name('ten_from_datum') & {NS+'Critical',NS+'TraceAgreement',NS+'PacketRoot',
                NS+'trace_line',NS+'model',ALIAS+'hs_response_exists'},'missing two-prime pencil return')
        for name,expected in {
            'coefficient_shift':['rw_marked','DistinctAxis','forall','forall','am_star','Not',
                                 'Aligned','Not','Aligned'],
            'coefficient_ray':['rw_marked','DistinctAxis','forall','forall','ro_positive','ro_positive',
                               'Aligned','Not','Aligned','Aligned'],
            'ray_diamond':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'ray_from_datum':['datum'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected coefficient ray inputs for '+name)
        require(ALIAS+'am_mul' in edges[NS+'CoefficientShift'] and
                NS+'CoefficientShift' in edges[NS+'coefficient_shift'] and
                not by_name('CoefficientShift') & {NS+'SymmetricRead',NS+'MirrorReading',NS+'SplitAt',
                    NS+'Critical',NS+'LocalOffset',NS+'TraceAgreement'} and
                {ALIAS+'ap_divide',NS+'coefficient_reality'} <= edges[NS+'coefficient_shift'] and
                {NS+'coefficient_shift',NS+'mirror_exists',NS+'mirror_value',NS+'mirror_exact'} <=
                edges[NS+'coefficient_ray'],'missing coefficient ray calculation')
        require({NS+'CoefficientShift',NS+'MirrorReading',NS+'LocalOffset',NS+'PrimeEquation',
                 NS+'PositivePower'} <= edges[NS+'RayDiamond'] and
                {NS+'two_five_laws',NS+'coefficient_ray'} <= edges[NS+'ray_diamond'] and
                {NS+'ray_diamond',NS+'reversal_laws',NS+'turn_exists',ALIAS+'hs_member_rule'} <=
                edges[NS+'ray_from_datum'] and not args[NS+'ray_model'] and
                {NS+'ray_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'ray_model'] and
                not by_name('ray_from_datum') & {NS+'Critical',NS+'TraceAgreement',NS+'PacketRoot',
                    NS+'trace_line',NS+'model',ALIAS+'hs_response_exists'},'missing mirror diamond proof')
        for name,expected in {
            'cycle_diamond':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'insertion_from_datum':['datum'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected insertion inputs for '+name)
        require({NS+'CoefficientShift',NS+'MirrorInsertion',NS+'MirrorReading',NS+'LocalOffset',
                 NS+'PrimeEquation',NS+'PositivePower'} <= edges[NS+'CycleDiamond'] and
                {NS+'ray_diamond',NS+'insertion_iff'} <= edges[NS+'cycle_diamond'] and
                {NS+'cycle_diamond',NS+'cycle_laws',NS+'turn_exists',ALIAS+'hs_member_rule'} <=
                edges[NS+'insertion_from_datum'] and not args[NS+'insertion_model'] and
                {NS+'insertion_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'insertion_model'] and
                not by_name('insertion_from_datum') & {NS+'Critical',NS+'TraceAgreement',NS+'PacketRoot',
                    NS+'trace_line',NS+'model',ALIAS+'hs_response_exists'},'missing cycle diamond proof')
        for name,expected in {
            'label_unit':['rw_marked','DistinctAxis','forall','hs_mirror','hs_read'],
            'label_iff':['rw_marked','DistinctAxis','forall','Not','MirrorReading'],
            'label_laws':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'label_from_datum':['datum'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected compact label inputs for '+name)
        require({ALIAS+'am_mul',ALIAS+'am_star',ALIAS+'hp_coords'} <= edges[NS+'CompactLabel'] and
                not by_name('CompactLabel') & {NS+'MirrorReading',NS+'MirrorInsertion',NS+'CoefficientShift',
                     NS+'SymmetricRead',NS+'Critical',ALIAS+'hs_read',NS+'GramCross'} and
                {NS+'gram_unit',NS+'compact_positive',NS+'exact_column_iff',NS+'polar_row_iff',
                 ALIAS+'hs_cube_modulus',ALIAS+'hs_mirror_law',ALIAS+'hs_compact'} <= edges[NS+'label_unit'] and
                {NS+'label_unit',NS+'mirror_value',ALIAS+'ap_divide'} <= edges[NS+'label_iff'],
                'missing compact label comparison')
        require({NS+'CoefficientShift',NS+'CompactLabel',NS+'MirrorInsertion'} <= edges[NS+'LabelLaws'] and
                {NS+'cycle_diamond',NS+'label_iff'} <= edges[NS+'label_laws'] and
                {NS+'label_laws',NS+'turn_exists',ALIAS+'hs_member_rule'} <= edges[NS+'label_from_datum'] and
                not args[NS+'label_model'] and {NS+'label_from_datum',ALIAS+'hs_response_exists'} <=
                edges[NS+'label_model'] and not by_name('label_from_datum') & {NS+'Critical',
                    NS+'TraceAgreement',NS+'PacketRoot',NS+'trace_line',NS+'model',ALIAS+'hs_response_exists'},
                'missing compact label recovery')
        for name,expected in {
            'mirror_bound':['rw_marked','DistinctAxis','forall','hs_mirror']+['other']*3+['IntrinsicSum']*2,
            'weak_label_iff':['rw_marked','DistinctAxis','forall'],
            'defect_bound':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'bound_examples':['rw_marked','DistinctAxis','forall','forall'],
            'defect_bound_from_datum':['datum'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected weak comparison inputs for '+name)
        require({ALIAS+'am_mul',ALIAS+'am_star',ALIAS+'hp_coords',ALIAS+'ro_real_square',
                 'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'} <= edges[NS+'WeakLabel'] and
                not by_name('WeakLabel') & {NS+'CompactLabel',NS+'MirrorReading',NS+'MirrorInsertion',
                    NS+'Critical',NS+'CoefficientShift',NS+'CellBound',NS+'TableGap',ALIAS+'hs_read'} and
                {NS+'label_unit',NS+'compact_cells',NS+'cell_trace',NS+'affine_multiple',
                 ALIAS+'hs_mirror_law'} <= edges[NS+'mirror_bound'] and
                NS+'mirror_bound' in edges[NS+'weak_label_iff'],'missing weak comparison')
        require({NS+'CoefficientShift',NS+'WeakLabel',NS+'CompactLabel',NS+'MirrorInsertion'} <=
                edges[NS+'DefectBound'] and {NS+'label_laws',NS+'weak_label_iff'} <= edges[NS+'defect_bound']
                and {NS+'defect_bound',NS+'bound_laws',NS+'bound_examples',ALIAS+'hs_member_rule'} <=
                edges[NS+'defect_bound_from_datum'] and not args[NS+'defect_bound_model'] and
                {NS+'defect_bound_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'defect_bound_model'] and
                not by_name('defect_bound_from_datum') & {NS+'Critical',NS+'TraceAgreement',NS+'PacketRoot',
                    NS+'trace_line',NS+'model',ALIAS+'hs_response_exists','Nat'},'missing weak recovery')
        transfer=by_name('transfer_from_datum')
        require([p[2] for p in args[NS+'transfer_from_datum'] if p[1]]==['Concise.ContactInput.datum']
                and len(args[NS+'transfer_from_datum'])==3,'unexpected shift input')
        require({NS+n for n in ('image_sum_total','exact_incoming','lifted_fixed','exact_shift_iff',
                'incoming_zero','finite_incoming','image_sum_unique','sum_remove','depth_laws',
                'cover_induction','grade_strip')} <= transfer,
                'incomplete transfer proof')
        require({NS+'exact_incoming',NS+'image_sum_total',NS+'lifted_fixed'} <= by_name('exact_shift_iff'),
                'missing complete row proof')
        require(NS+'sum_remove' in by_name('image_sum_unique'),'missing enumeration independence')
        require(not transfer & {NS+'forward_fixed',NS+'model',NS+'native_model',
                ALIAS+'hs_response_exists',NS+'Boundary',NS+'Critical'} and
                not any(n=='Nat' or n.startswith('Nat.') for n in transfer),'external transfer supplier')
        require(not by_name('TransferLaws') & {NS+'Grade',NS+'LevelLaws',NS+'Depth',NS+'FiniteImages',
                ALIAS+'rc_count',NS+'Gaussian',NS+'PrimeEquation'},'grade or finiteness in transfer statement')
        require({NS+'transfer_laws',NS+'TransferLaws'} <= by_name('from_datum'),'missing transfer record')
        conditions=[p[2] for p in args[NS+'from_datum'] if p[1]]
        require(conditions==['Concise.ContactInput.datum'] and len(args[NS+'from_datum'])==3,
                'unexpected datum requirement')
        require(not args[NS+'model'],'model has a premise')
        require(not by_name('from_datum') & {ALIAS+'hs_response_exists',ALIAS+'hs_separated_entry',
                NS+'model',ALIAS+'hs_model_base'},'universal result depends on example')
        for proof in ('packet_laws','path_dependence','composite_laws','trace_laws','core_laws'):
            require([p[2].split('.')[-1] for p in args[NS+proof] if p[1]]==
                    ['rw_marked','DistinctAxis','Turn','RootMotion','forall','forall'],
                    'unexpected path premise')
        require(NS+'composite_laws' in edges[NS+'spectral_laws'] and
                {NS+x for x in ('trace_total','trace_recover','trace_recover_product','trace_expand',
                 'sum_product_fibre','euler_laws','diamond_orders','diamond_value','via_factors',
                 'diamond_equal','diamond_zero','diamond_gap','via_formula','diamond_formula',
                 'cube_readings','packet_continuant')} <= by_name('composite_laws'),
                'missing composite result')
        require({NS+x for x in ('continuant_step','packet_normalize','cell_multipliers',
                'prime_returns','packet_scale','ContinuantPath')} <= by_name('packet_continuant') and
                not by_name('ContinuantPath') & {NS+'Packet',NS+'NormStep',NS+'PrimeEquation',
                NS+'Critical',NS+'PacketRoot'},'incomplete continuant reduction')
        require({NS+x for x in ('cube_orders','cube_path','packet_extend','cube_formula',
                'packet_normalize','continuant_three','continuant','triple_offset','all_traces',
                'triple_total','triple_rotate','triple_flip','cyclic_flip')} <= by_name('cube_readings')
                and not by_name('CubePath') & {NS+'CubeReading',NS+'ContinuantThree',
                NS+'TripleTrace',NS+'PrimeEquation'},'incomplete cube calculation')
        require(not by_name('composite_laws') & {NS+'Critical',NS+'packet_energy',NS+'first_packet',
                NS+'distinct_primes',NS+'packet_line',NS+'boundary_line'} and not any(
                n=='Nat' or n.startswith('Nat.') for n in by_name('composite_laws')),
                'composites must be independent of the line and examples')
        require(NS+'path_dependence' in edges[NS+'spectral_laws'] and
                {NS+x for x in ('distinct_primes','prime_factor','ordered_path','two_formula',
                 'packet_scale','scaled_advance','packet_extend','cell_multipliers')} <=
                by_name('path_dependence') and not by_name('path_dependence') &
                {NS+'packet_line',NS+'first_packet',NS+'Critical'},'missing path order test')
        require({NS+x for x in ('packet_energy','packet_gain','cell_multipliers',
                'adjoint_pairing','energy_add','energy_close','shift_iff')} <= by_name('packet_line')
                and not by_name('packet_line') & {NS+'first_packet',NS+'prime_root',
                NS+'prefix_energy',NS+'boundary_line'},'missing prime energy calculation')
        require(not by_name('PacketRoot') & {NS+'Critical',NS+'PrimeEquation',NS+'Boundary',
                NS+'SpectralLaws',ALIAS+'ro_real_square',ALIAS+'ro_positive'},
                'extra condition in packet root')
        require({NS+x for x in ('packet_laws','packet_line','first_packet','unit_packet',
                'first_cell_step','prime_root','prime_step_iff','packet_extend','cell_unique',
                'cell_step')} <= by_name('spectral_laws'),'incomplete prime paths')
        require(not by_name('first_packet') & {NS+'Critical',NS+'packet_line',NS+'packet_energy'},
                'prime example depends on line test')
        require({NS+'reading_laws',NS+'adjoint_pairing',NS+'packet_laws'} <= edges[NS+'spectral_laws'],
                'missing spectral proof')
        require({NS+x for x in ('SpectralLaws','channel_balance','casimir_real','mode_test',
                'line_examples','channel_diagonal','ratio_central','packet','persistent',
                'reading_laws','adjoint_pairing')} <= by_name('from_datum'),
                'missing spectral proof')
        require({NS+x for x in ('Boundary','EndpointLaws','Edge','Prefix','edge_gain','prefix_energy',
                'boundary_energy','shift_iff','first_boundary','prefix_total','prefix_unique',
                'boundary_certificate','boundary_line','casimir_fibre','exponent_pair','boundary_swap',
                'node_equations','positive_gap','forward_fixed','reciprocal_nonzero')} <= by_name('from_datum'),
                'missing endpoint or reference result')
        require(not by_name('Boundary') & {NS+'Critical',ALIAS+'ro_real_square',ALIAS+'ro_positive',
                NS+'SpectralLaws',ALIAS+'hs_central'},'spectral condition hidden in boundary')
        require(not by_name('first_boundary') & {NS+'Critical',NS+'boundary_line',NS+'boundary_energy'},
                'witness depends on line test')
        require(not by_name('boundary_line') & {NS+'first_boundary',NS+'first_step',NS+'first_square'},
                'general boundary uses example')
        require(not by_name('casimir_fibre') & {NS+'Critical', NS+'Boundary'},
                'spectral restriction on Weyl fibre')
        require(not by_name('node_laws') & {NS+'Critical',NS+'Boundary',NS+'Casimir',NS+'Incoming'},
                'node equations assume spectral input')
        for name,expected in {
            'boundary_line':['rw_marked','DistinctAxis','Boundary'],
            'first_boundary':['rw_marked'],
            'boundary_swap':['rw_marked','IntrinsicSum'],
            'exponent_pair':['rw_marked','IntrinsicSum','Casimir'],
            'node_laws':['rw_marked','forall','forall'],
            'forward_fixed':['rw_marked','forall','forall','forall'],
            'transfer_laws':['rw_marked','DistinctAxis','RootMotion'],
        }.items():
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                    'unexpected premises for '+name)
        require({ALIAS+'hs_response_exists',ALIAS+'hs_after_reply',ALIAS+'hs_later',
                ALIAS+'hs_course_exact',NS+'persistent'} <= by_name('model'),'incomplete return')
        require({ALIAS+'am_star',ALIAS+'am_mul',NS+'Critical',NS+'Casimir',ALIAS+'hs_central'}
                <= by_name('SpectralLaws'),'lost an intrinsic operation')
        require(not by_name('SpectralLaws') & {'Concise.ContactInput.datum',ALIAS+'rax_solution',
                ALIAS+'hs_shared',ALIAS+'hs_ongoing'},'assumed the original solution')
        require({NS+'trace_laws',NS+'core_laws'} <= edges[NS+'spectral_laws'] and
                {NS+'TraceLaws',NS+'CoreLaws'} <= edges[NS+'SpectralLaws'],'missing trace or core result')
        require({NS+x for x in ('columns_area','area_step','norm_mul','prime_of_edge','packet_columns',
                'packet_normalize','interior_trace','last_diagonal','cube_diagonal','strip_first',
                'packet_disagrees','packet_line','packet_energy')} <= by_name('trace_laws'),
                'incomplete two-column calculation')
        require({NS+x for x in ('shift_square','trace_agreement','trace_zero','trace_witness',
                'edge_of_prime','distinct_primes','trace_order_gap','four_swap','first_column',
                'order_defect','defect_next','area_step')} <= by_name('midpoint_agreement'),
                'missing order comparison')
        require({NS+x for x in ('trace_line','trace_balance','trace_negative','first_trace')} <=
                edges[NS+'trace_laws'],'missing loop root result')
        require({NS+'column_turn',NS+'local_laws'} <= edges[NS+'trace_laws'] and
                {NS+'QuarterLaw',NS+'LocalLaws'} <= edges[NS+'TraceLaws'],'missing local or turn laws')
        require({NS+x for x in ('trace_closed','exact_approach','compact_axis','unit_shift','trace_denominator')} <=
                edges[NS+'trace_laws'] and {NS+x for x in ('trace_line','compact_axis','line_bound')} <=
                by_name('trace_closed'),'missing trace limit proof')
        require(NS+'deletion_laws' in edges[NS+'trace_laws'] and NS+'DeletionLaws' in
                edges[NS+'TraceLaws'] and {NS+x for x in ('deletion_return','deletion_total',
                'deletion_extension','deletion_change','deletion_graph','deletion_joint',
                'deletion_product','quotient_norm','deletion_conjugate','deletion_data',
                'mirror_laws','transpose_skew','transpose_ratio','real_and_skew','split_real',
                'diagonal_unit','paired_coefficient','coefficient_reality','removed_multiple')} |
                {ALIAS+'hs_center_iff',ALIAS+'hs_phase_central'} <= by_name('deletion_laws'),
                'incomplete deletion argument')
        require([p[2].split('.')[-1] for p in args[NS+'deletion_laws'] if p[1]]==
                ['rw_marked','DistinctAxis','forall','forall','Turn'],'unexpected deletion premise')
        require({ALIAS+'am_mul','Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'} <= edges[NS+'DeletionAction'] and
                not by_name('DeletionAction') & {NS+'Critical',NS+'SplitAt',NS+'NormAt',
                    NS+'SymmetricRead',ALIAS+'am_star',ALIAS+'hs_central'} and
                not by_name('paired_coefficient') & {NS+'Critical',NS+'trace_line',
                    NS+'deletion_conjugate',NS+'coefficient_reality'} and
                not by_name('deletion_laws') & {NS+'Critical',NS+'trace_line',NS+'Casimir'},
                'circular deletion argument')
        require(NS+'contact_laws' in edges[NS+'trace_laws'] and
                NS+'ContactLaws' in edges[NS+'TraceLaws'] and
                {NS+n for n in ('read_laws','common_contact_iff','reflection_laws',
                                'reflection_examples')} <= edges[NS+'contact_laws'] and
                {NS+n for n in ('contact_force','contact_pairing','contact_tables','scalar_line',
                   'contact_mixed','contact_diagonal','contact_path','contact_exists','pair_survives',
                   'realize_deletion','deletion_injective','reflected_product','reflects_swap',
                   'reflected_unique')} <= by_name('contact_laws') and
                {ALIAS+n for n in ('sgl_project','aq_second','ap_linear','am_cancel','ap_contact')}
                    <= edges[NS+'contact_force'] and
                {NS+'contact_path',NS+'contact_diagonal'} <= edges[NS+'common_contact_iff'] and
                {NS+'reflected_product',NS+'reflected_unique'} <= edges[NS+'reflection_laws'] and
                {NS+'realize_deletion',NS+'reflection_laws'} <= edges[NS+'reflection_examples'] and
                {NS+'read_examples',NS+'read_action',NS+'deletion_data',NS+'recover_removed',
                 NS+'quotient_norm',NS+'mul_star',ALIAS+'aq_quad'} <= by_name('reflection_examples'),
                'missing contact proof')
        require([p[2].split('.')[-1] for p in args[NS+'contact_laws'] if p[1]] ==
                ['rw_marked','DistinctAxis','forall','forall','Turn'] and
                [p[2].split('.')[-1] for p in args[NS+'reflection_laws'] if p[1]] ==
                ['rw_marked','DistinctAxis','forall','forall','Not','NormAt','Aligned','Not','Aligned','Not'],
                'unexpected contact premise')
        # am_mul in DeletionAction uses paired motions. The incidence predicates
        # themselves use only conjunction and existence. Pin exact direct dependencies.
        require(all(edges[NS+n]=={'And','Exists'} for n in ['Survives','CommonContact']) and
                edges[NS+'Reflects']=={NS+'Survives',NS+'DeletionAction'} and
                not by_name('Reflects') & {ALIAS+'hs_central',NS+'MixedTransport',
                    NS+'ReciprocalRead',NS+'NormAt',ALIAS+'am_star',NS+'ReadRoots'} and
                not by_name('contact_force') & {NS+'ReadLaws',NS+'ReflectionLaws',ALIAS+'hs_central'} and
                not by_name('contact_laws') & {NS+'Critical',NS+'Casimir',NS+'trace_line',
                    NS+'trace_closed',NS+'TraceAgreement'},
                'circular contact proof')
        require({NS+'read_laws'} <= edges[NS+'trace_laws'] and
                NS+'ReadLaws' in edges[NS+'TraceLaws'] and
                {NS+n for n in ('two_five','read_examples','read_diamond','graph_center',
                    'recover_removed','deletion_square','deleted_product','read_roots',
                    'read_root_sum','split_energy','root_discriminant','read_action',
                    'reciprocal_read','reciprocal_products','reciprocal_cross',
                    'reciprocal_cubic','reciprocal_fibre','sum_product_fibre','three_labels',
                    'real_read_label','unit_central_both')} <= by_name('read_laws') and
                ALIAS+'hs_real_cube' in edges[NS+'reciprocal_cubic'] and
                ALIAS+'hs_fixed_shift' in edges[NS+'real_read_label'],
                'missing joint reading proof')
        require([p[2].split('.')[-1] for p in args[NS+'read_laws'] if p[1]] ==
                ['rw_marked','DistinctAxis','forall','forall','Turn'] and
                [p[2].split('.')[-1] for p in args[NS+'read_diamond'] if p[1]] ==
                ['rw_marked','DistinctAxis','forall','forall','Aligned','Not','Aligned','Not'],
                'unexpected joint reading premise')
        require({NS+'NormAt',ALIAS+'am_mul'} <= edges[NS+'ReciprocalRead'] and
                not by_name('ReciprocalRead') & {ALIAS+'hs_central',NS+'DeletionAction',
                    NS+'ReadDiamond',NS+'SplitAt',NS+'PrimeEquation'} and
                not by_name('DeletionSquare') & {ALIAS+'hs_central',NS+'NormAt',
                    NS+'ReciprocalRead',NS+'ReadDiamond',NS+'PrimeEquation'} and
                not by_name('reciprocal_cubic') & {NS+'ReadLaws',NS+'read_examples',
                    NS+'PrimeEquation',ALIAS+'hs_central'} and
                not by_name('read_laws') & {NS+'Critical',NS+'Casimir',NS+'trace_line',
                    NS+'trace_closed',NS+'TraceAgreement'},
                'circular joint reading proof')
        require(NS+'two_five_laws' in edges[NS+'trace_laws'] and NS+'TwoFiveLaws' in
                edges[NS+'TraceLaws'] and {NS+x for x in ('real_fibre','sum_product_fibre',
                'split_real','diamond_real','defect_real','prime_divides_product','local_offset',
                'powers_apart','two_five','prime_five','first_atom','factor_five')} <=
                by_name('two_five_laws'),'incomplete two-prime test')
        require(not by_name('two_five_laws') & {NS+x for x in ('Critical','Casimir',
                'trace_line','trace_closed','adjoint_shift','transfer_laws','TraceGap')} and
                not by_name('PositivePower') & {NS+'Divides',NS+'PrimeEquation'},
                'circular two-prime test')
        require(NS+'Critical' not in by_name('TraceApproach') and
                {NS+'PathTrace',NS+'RadialGram'} <= by_name('TraceApproach'),
                'circular or incomplete trace approximation')
        require({NS+x for x in ('columns_area','flux_matrix','matrix_square_iff','matrix_square',
                'matrix_converse','positive_scale','normalize','scaled_square','scaled_converse',
                'unscale_square','scaled_four','scaled_single','scaled_total')} <= by_name('column_turn')
                and not by_name('SquareMinusOne') & {NS+'Diagonal',NS+'PathTrace',NS+'QuarterLaw'},
                'incomplete normalized square')
        require({NS+x for x in ('local_witness','distinct_primes','local_diamond','local_offset',
                'local_path','packet_normalize','local_value','continuant_step','cell_multipliers',
                'adjoint_shift','split_shift','split_defect','split_boundary','adjoint_gap',
                'mixed_gap','endpoint_positive','norm_zero')} <= by_name('local_laws'),
                'incomplete local comparison')
        require(not by_name('LocalVia') & {NS+'SplitAt',NS+'TraceGap',NS+'LocalOffset',NS+'Casimir'}
                and not by_name('local_laws') & {NS+'Critical',NS+'Casimir',NS+'trace_line',NS+'packet_line',
                NS+'model',NS+'first_packet'} and not any(n=='Nat' or n.startswith('Nat.')
                for n in by_name('local_laws')),'circular local comparison')
        for name in ('local_witness','local_laws'):
            require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==
                    ['rw_marked','DistinctAxis','Turn','forall','forall','forall'],
                    'unexpected local premise')
        require({NS+x for x in ('trace_energy','trace_balance','edge_positive','prime_of_edge',
                'columns_area','area_step','double_column','repeat_energy','combine_step','norm_energy',
                'second_energy','edge_gain','energy_close','shift_iff')} <= by_name('trace_line') and
                {ALIAS+'ro_trichotomy',NS+'trace_energy'} <= by_name('trace_negative'),
                'incomplete loop energy')
        require(not by_name('PathTrace') & {NS+x for x in ('Critical','TraceAgreement','Energy',
                'PrimeEquation','CoreValue','Casimir')} and not by_name('trace_energy') &
                {NS+'Critical',NS+'trace_agreement',NS+'packet_line',NS+'packet_energy',NS+'first_trace',
                NS+'first_packet',NS+'CoreReading'} and
                not by_name('first_trace') & {NS+'trace_energy',NS+'trace_line',NS+'Critical'},
                'circular loop test')
        require(not by_name('TraceAgreement') & {NS+x for x in ('Critical','PacketRoot','PrimeEquation',
                'TraceLaws','CoreValue','Area','Casimir')} and not by_name('midpoint_agreement') &
                {NS+'Critical',NS+'packet_line',NS+'packet_energy'},'circular trace comparison')
        require({NS+x for x in ('core_reading','core_reading_iff','cell_path_norm','norm_path_cells',
                'core_path_total','core_path_unique','channel_swap','channel_single','norm_path_strip',
                'prime_divides_product','norm_path_unit','norm_path_unique','prime_of_edge','edge_of_prime')}
                <= by_name('core_reading'),'incomplete core descent')
        require({NS+x for x in ('core_reading','core_prime','core_base','core_divisor','core_step',
                'core_zero','core_channels','core_identity','core_components','channel_invariant')}
                <= by_name('core_laws'),'missing core recurrence')
        require(not by_name('CoreReading') & {NS+'PrimeEquation',NS+'CorePath',NS+'Factorization'} and
                not by_name('core_laws') & {NS+'TraceAgreement',NS+'Critical',NS+'PathTrace',
                NS+'PacketRoot',NS+'packet_energy',NS+'distinct_primes'} and not any(
                n=='Nat' or n.startswith('Nat.') for n in by_name('core_laws') | by_name('trace_laws')),
                'additional core input or external count')
    require(DISTINCT_AXIS in edges[NS+'probe_pin'],'missing scalar separation result')
    geometry={ALIAS+x for x in ('rw_marked','sgl_frame','hs_rebuild','ls_marked',
              'rax_solution','hs_shared','hs_ongoing','cpx_base')}
    require(not by_name('probe_pin') & geometry and
            ALIAS+'hs_exact_factor' in edges[NS+'probe_pin'],'geometry in axis separation')
    require(not by_name('AxisReturn') & (geometry | {DISTINCT_AXIS,ALIAS+'ent_same',
            NS+'RootMotion',NS+'Turn','Concise.ContactInput.datum',NS+'ProbeReturn'}),
            'assumed geometry or orientation in axis test')
    recovered=by_name('axis_recover')
    require({NS+x for x in ('axis_frame','label_symmetry','label_bridge','probe_pin',
            'labels_return','probe_chain')} | {ALIAS+x for x in ('wa_positive','sgl_project',
            'sgl_literal','ir_carry_push_sum')} <= recovered,'missing return calculation')
    require(not recovered & ((geometry-{ALIAS+'sgl_frame'}) | {NS+'return_labels',
            NS+'axis_return',NS+'probe_return',NS+'probe_mark',ALIAS+'hs_member_write',
            ALIAS+'hs_exact_criterion',NS+'forced_turns',NS+'RootMotion'}),
            'imported frame or forward selection in axis recovery')
    require({NS+'turns_at',NS+'axis_frame',ALIAS+'rw_fixed',ALIAS+'an_simultaneous'} <=
            edges[NS+'axis_turns'] and not by_name('axis_turns') & {NS+'forced_turns',
            ALIAS+'hs_rebuild',ALIAS+'hs_two_turns',ALIAS+'hs_exact_criterion',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.TableSelected'},
            'turns must use the recovered mark')
    require(not args[NS+'small_recorded'] and not args[NS+'small_counterexample'] and
            {NS+'small_member_rule',NS+'small_opposite',NS+'small_fixed',NS+'small_reads',
            NS+'forced_turns',ALIAS+'pure_record_write'} <= by_name('small_recorded')
            and ALIAS+'hs_member_write' not in by_name('small_member_rule'),
            'incomplete small table counterexample')
    reverse=by_name('probe_recover')
    require({NS+'probe_mark',NS+'probe_pin',ALIAS+'hs_exact_factor',
            ALIAS+'hs_rebuild',ALIAS+'rw_across'} <= reverse,'incomplete probe recovery')
    require(not reverse & {NS+'probe_match',NS+'probe_return',NS+'probe_from_datum',
            ALIAS+'rax_solution',ALIAS+'hs_shared',ALIAS+'hs_exact_criterion',ALIAS+'hs_member_write'},
            'forward solution in probe recovery')
    require(not by_name('ProbeReturn') & {'Concise.ContactInput.datum',DISTINCT_AXIS,
            ALIAS+'rax_solution',ALIAS+'hs_shared',ALIAS+'hs_ongoing'},
            'assumed solution in probe return')
    require(ALIAS+'hs_match_twice' in edges[NS+'probe_match'] and
            not by_name('probe_total') & {NS+'Gaussian',NS+'CellRatio',NS+'ball_read'},
            'not a global probe')
    require(not by_name('registers_recover') & {NS+'registers_of_ongoing',NS+'registers_from_datum',
            NS+'common_model',ALIAS+'hs_response_exists'},'construction in record recovery')
    require(set(return_inputs()) | {NS+'flag_pin',NS+'root_exists',ALIAS+'hs_compact_projective',
            ALIAS+'ls_universal',ALIAS+'hs_exact_decode',ALIAS+'au_pair'} <= edges[NS+'joined_returns']
            and NS+'joined_returns' in edges[NS+'registers_of_ongoing'],'missing joint datum application')
    require(not args[NS+'common_model'],'common model has a premise')
    require({NS+x for x in ('AtSolution','apply_frame','frame_interchange','presented_at',
            'presented_again','registers_of_ongoing','common_model','Registers','Book',
            'native_laws','probe_return','axis_return','height_return','euler_laws')} | {ALIAS+'hs_later',ALIAS+'hs_response_exists',
            ALIAS+'hs_compact_projective'} <= by_name('model_book'),'missing common frame')
    require(ALIAS+'hs_member_read' in edges[NS+'book_read'] and
            not by_name('book_read') & {NS+'common_model',NS+'model_book',NS+'registers_of_ongoing',
            ALIAS+'hs_member_write'},'circular book reading')
    require({NS+'model_book',NS+'book_read',ALIAS+'hs_member_read'} <= edges[NS+'book_return']
            and {NS+'return_read',NS+'book_read'} <= edges[NS+'return_replay']
            and not by_name('return_replay') & {NS+'common_model',NS+'model_book',NS+'book_return',
            ALIAS+'hs_member_write'},'incomplete or circular book return')
    require({NS+'axis_frame',ALIAS+'rw_fixed',ALIAS+'rax_recover',ALIAS+'rax_literal',
             ALIAS+'hs_course_continue',ALIAS+'hs_productive_iff'} <= edges[NS+'observed_continue'] and
            {NS+'AxisReturn','Concise.ContactInput.observe'} <= edges[NS+'ObservedPair'] and
            not by_name('ObservedPair') & {NS+'Book',NS+'Registers',NS+'AtSolution',
                'Concise.ContactInput.datum',ALIAS+'hs_ongoing',ALIAS+'rax_solution',ALIAS+'hs_shared'},
            'assumed solution in observation test')
    require({NS+'observed_read',NS+'observed_write',NS+'registers_of_ongoing'} <= edges[NS+'reapply'] and
            {NS+'fold_build',NS+'fold_extract',NS+'fold_use',NS+'reapply',ALIAS+'hs_later'} <= edges[NS+'refold'] and
            {ALIAS+'hs_member_read',ALIAS+'hs_course_read',NS+'fold_extract'} <= edges[NS+'fold_after'] and
            {NS+'refold',NS+'fold_build',NS+'registers_read'} <= edges[NS+'roster_return'] and
            not by_name('roster_return') & {NS+'common_model',NS+'model_book',ALIAS+'hs_response_exists'} and
            not by_name('roster_read') & {NS+'roster_return',NS+'refold',NS+'reapply',NS+'common_model',
                NS+'model_book',NS+'fold_build',ALIAS+'hs_member_write'} and
            ALIAS+'hs_member_read' in edges[NS+'roster_read'],'missing or circular roster recovery')
    require({STATE+'dual_tests_start',STATE+'dual_tests_datum',STATE+'datum_returns_at',
             STATE+'ReturnsAt.source',STATE+'joint_height_recovery'} <= edges[NS+'frame_chart'] and
            NS+'Presented' in edges[NS+'frame_chart'] and
            not by_name('frame_chart') & {NS+'AtSolution',NS+'common_model',NS+'registers_of_ongoing'},
            'missing source on displayed chart')
    require({NS+'frame_chart',NS+'presented_again',NS+'chart_factor',STATE+'OrbitSource.height_unique',
                STATE+'OrbitSource.incidence_same',STATE+'OrbitSource.marks'} <= edges[NS+'chart_compare'] and
            {STATE+'factor_contact',STATE+'start_equiv',STATE+'factor_of_form'} <= edges[NS+'chart_factor'] and
            NS+'chart_compare' in edges[NS+'chart_records'],'unproved chart comparison')
    require({NS+'projection_laws',ALIAS+'hs_member_rule',ALIAS+'hs_exact_criterion'} <=
            edges[NS+'projection_from_datum'] and not args[NS+'projection_model'] and
            {NS+'projection_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'projection_model']
            and not by_name('projection_laws') & {NS+'native_model',ALIAS+'hs_response_exists',
               'Concise.ContactInput.datum',ALIAS+'hs_member_write'},'incomplete projection recovery')
    require({NS+'residual_gram',NS+'hs_projection',NS+'polar_minimum',NS+'polar_sides'} <=
            edges[NS+'projection_laws'] and
            {NS+'hs_drop_total',NS+'hs_drop_unique',NS+'hs_drop_value',NS+'hs_residual_gram'} <=
            edges[NS+'residual_gram'] and NS+'hs_residual' in edges[NS+'hs_projection'] and
            {ALIAS+'hp_incidence',ALIAS+'hp_polar_total',ALIAS+'hp_line_iff',
             ALIAS+'hp_lagrange',ALIAS+'hp_norm'} <= edges[NS+'polar_sides'],
            'missing signed projection or polar comparison')
    require({NS+'compact_incident_point',NS+'compact_drop_gap',NS+'hs_projection'} <=
            edges[NS+'polar_minimum'] and {NS+'drop_second',NS+'drop_difference',NS+'drop_zero_iff',
            NS+'compact_square',ALIAS+'hs_anisotropic'} <= edges[NS+'compact_drop_gap'] and
            {NS+'drop_mixed',NS+'hs_decompose'} <= edges[NS+'drop_second'] and
            NS+'polar_minimum' in edges[NS+'polar_least_iff'],'missing compact minimum proof')
    require(not args[NS+'projective_model'] and
            {NS+'projective_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'projective_model']
            and {NS+'projection_laws',NS+'projective_laws',ALIAS+'hs_member_rule',ALIAS+'hs_exact_criterion'}
            <= edges[NS+'projective_from_datum'] and
            {NS+x for x in ('unit_volume_iff','det_volume','volume_pole','volume_spread','join_of_span',
              'polar_row_iff','join_ray_iff','volume_motion','hp_wrong_slot')} <= edges[NS+'projective_laws']
            and not by_name('projective_laws') & {ALIAS+'hs_response_exists',NS+'projection_model',
            NS+'native_model','Concise.ContactInput.datum',ALIAS+'hs_member_write'},
            'missing projective recovery')
    require(not by_name('SamePolar') & {ALIAS+'hs_smul',ALIAS+'hs_read',NS+'hs_projective'} and
            {NS+'polar_pivot',NS+'polar_factor',NS+'polar_of_multiple',ALIAS+'hs_compare'} <=
            edges[NS+'polar_row_iff'] and {NS+'join_polar_iff',NS+'polar_row_iff'} <= edges[NS+'join_ray_iff']
            and NS+'join_combination' in edges[NS+'join_of_span'] and
            {NS+'join_ray_iff',NS+'hs_projective',ALIAS+'hp_line_iff'} <= edges[NS+'join_line_iff']
            and {ALIAS+'hp_complement',ALIAS+'hp_dependence'} <= edges[NS+'join_pole'],
            'incomplete incidence or span descent')
    require(not by_name('AlternatingVolume') & {NS+'hp_det',NS+'VolumeMatch',NS+'VolumePole',
            ALIAS+'hp_wedge',NS+'volume_unit'} and
            {NS+'volume_all',NS+'volume_unit'} <= edges[NS+'volume_classification']
            and {NS+'volume_flip',NS+'volume_repeat',NS+'volume_column'} <= edges[NS+'volume_all']
            and {NS+'volume_add',NS+'volume_scale'} <= edges[NS+'volume_column'] and
            NS+'volume_exchange' in edges[NS+'volume_flip'] and
            NS+'volume_classification' in edges[NS+'unit_volume_iff'],'incomplete volume classification')
    require({NS+'hp_scaled_unique',NS+'volume_classification',ALIAS+'hp_dependence'} <=
            edges[NS+'volume_pole'] and {NS+'volume_polar',NS+'polar_read_iff',ALIAS+'hp_line_iff'} <=
            edges[NS+'volume_spread'] and {NS+'volume_classification',NS+'hp_gram_total'} <= edges[NS+'volume_gram']
            and {NS+'hp_mixed_gram_det',NS+'hp_transpose_det',NS+'hp_volume_exact',NS+'hp_correct_det'} <=
            by_name('volume_gram'),'missing volume comparison')
    require({NS+'hp_unitary_of',NS+'hp_unitary_covariance'} <= edges[NS+'volume_motion']
            and {NS+'hp_matrix_of',NS+'hp_unitary_det',ALIAS+'hs_preserving_rigid'} <= by_name('volume_motion')
            and {NS+'hp_covariance',NS+'hp_volume'} <= edges[NS+'hp_line_basis']
            and NS+'side_motion' in edges[NS+'side_line_motion'] and
            {NS+'side_self',NS+'side_ratio',NS+'side_minor_iff'} <= edges[NS+'side_vertex'],
            'incomplete signed covariance')
    require({NS+'hs_projection',NS+'polar_of_multiple',ALIAS+'hs_anisotropic'} <=
            edges[NS+'compact_column_iff'] and ALIAS+'hp_binet' in edges[NS+'real_quadrance'] and
            {ALIAS+'hp_cross_pair',ALIAS+'hp_transpose'} <= edges[NS+'exchanged_minor'],
            'missing compact incidence or minor supplier')
    require({NS+'Focus',ALIAS+'hp_minor'} <= edges[NS+'BisectorValue'] and
            not by_name('BisectorValue') & {ALIAS+'hs_div',ALIAS+'hs_read',NS+'SamePolar',
            NS+'DefectScale',NS+'PolarMinimum'} and NS+'bisector_gap' in edges[NS+'bisector_iff']
            and NS+'bisector_minor' in edges[NS+'bisector_gap'] and
            {NS+'focus_target_scale',NS+'focus_probe_scale',ALIAS+'hp_minor_scale'} <=
            edges[NS+'bisector_scale'] and {NS+'polar_row_iff',NS+'bisector_scale'} <=
            edges[NS+'bisector_descend'] and {NS+'bisector_motion',ALIAS+'hs_preserving_rigid'} <=
            edges[NS+'bisector_image'],'incomplete signed bisector calculation')
    require(len(args[NS+'bisectors_from_datum'])==3 and not args[NS+'bisector_model'] and
            {ALIAS+'hs_response_exists',NS+'bisectors_from_datum'} <= edges[NS+'bisector_model'] and
            {NS+'projection_laws',NS+'projective_laws',NS+'bisector_laws',ALIAS+'hs_member_rule'} <=
            edges[NS+'bisectors_from_datum'] and {NS+'exact_column_iff',NS+'bisector_iff',
            NS+'bisector_projective',NS+'bisector_image'} <= edges[NS+'bisector_laws'] and
            ALIAS+'hs_response_exists' not in by_name('bisectors_from_datum'),'missing bisector recovery')
    for name, expected in {
        'cross_domain':['rw_marked','DistinctAxis']+['hp_axes']*5,
        'cross_lifts':['rw_marked','DistinctAxis']+['hp_axes']*9+['SameJoin']*4,
        'complement_eval':['rw_marked','hp_polar','hs_pair','hs_pair','hp_coords','hs_pair','am_mul'],
        'complement_laws':['rw_marked','DistinctAxis'],
        'pencil_conjugate':['rw_marked','DistinctAxis','hp_coords','hs_pair','Not']+
            ['hp_coords']*4+['hs_pair']*4+['am_star'],
        'pencil_chart':['rw_marked','DistinctAxis','Aligned','IntrinsicSum','IntrinsicSum'],
        'pencil_turn':['rw_marked','DistinctAxis'],
        'pencil_laws':['rw_marked','DistinctAxis'],
        'pencils_from_datum':['datum'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected pencil inputs for '+name)
    require({NS+'hp_det',NS+'LineCross',NS+'PencilMember'} <= edges[NS+'PencilCross']
            and {NS+'hp_det',ALIAS+'hs_pair'} <= edges[NS+'PencilMember']
            and not by_name('PencilCross') & {NS+'complement_eval',NS+'ScaledPole',NS+'pencil_chart',
                ALIAS+'hp_polar',NS+'SamePolar',NS+'SameJoin',ALIAS+'hs_read'}
            and not by_name('LineCross') & {ALIAS+'hs_div',ALIAS+'am_star',ALIAS+'hs_pair'},
            'circular pencil definition')
    require({NS+'volume_classification',NS+'cross_transport'} <= edges[NS+'cross_volume']
            and NS+'hp_volume_mulVec' in edges[NS+'cross_matrix']
            and {NS+'fraction_scale',NS+'cross_at'} <= edges[NS+'cross_transport']
            and {NS+'hp_change_wedge',NS+'hp_dot_scale'} <= edges[NS+'transverse_minor']
            and NS+'transverse_scale' in edges[NS+'cross_transverse']
            and {NS+'join_ray_iff',NS+'pole_eval_iff'} <= edges[NS+'lift_scale']
            and {NS+'lift_scale',NS+'lift_both',NS+'cross_transport'} <= edges[NS+'cross_lifts'],
            'missing line or lift transport')
    require({NS+'pole_eval_iff',ALIAS+'hp_lagrange_minor'} <= edges[NS+'complement_eval']
            and {NS+'normalized_eval',NS+'normalized_span',NS+'normalized_bracket',
                 NS+'scaled_pole_total'} <= edges[NS+'complement_laws']
            and {NS+'join_pole',NS+'complement_live'} <= edges[NS+'normalized_span']
            and {NS+'complement_eval',NS+'polar_pivot'} <= edges[NS+'complement_live']
            and NS+'normalized_eval' in edges[NS+'normalized_bracket']
            and {NS+'fraction_star',NS+'fraction_scale',NS+'complement_bracket'} <= edges[NS+'cross_complements']
            and NS+'complement_eval' in edges[NS+'complement_bracket']
            and {NS+'member_join',NS+'cross_lifts'} <= edges[NS+'pencil_at']
            and {NS+'cross_complements',NS+'pencil_at',NS+'complement_member',ALIAS+'hp_polar_total'} <=
                edges[NS+'pencil_conjugate'],'missing pencil polarity proof')
    require({NS+'cross_chart',NS+'pencil_conjugate',NS+'pencil_unique'} <= edges[NS+'pencil_chart']
            and {NS+'pencil_chart',ALIAS+'an_quarter'} <= edges[NS+'pencil_turn']
            and {NS+'complement_laws',NS+'pencil_graph',NS+'pencil_compatible',NS+'pencil_turn',
                NS+'pencil_chart'} <= edges[NS+'pencil_laws'] and not args[NS+'pencil_model']
            and {NS+'pencils_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'pencil_model']
            and {NS+'pencil_laws',NS+'bisector_laws',ALIAS+'hs_member_rule'} <= edges[NS+'pencils_from_datum']
            and ALIAS+'hs_response_exists' not in by_name('pencils_from_datum'),'missing pencil recovery')
    for name, expected in {
        'gram_domain':['rw_marked']+['Aligned']*4,
        'gram_scale':['rw_marked']+['Aligned']*4+['Not']*4+['hs_smul']*4,
        'gram_chart':['rw_marked','DistinctAxis','Aligned'],
        'gram_mirror':['rw_marked','Aligned'],
        'mirror_exists':['rw_marked','Aligned','Not','Aligned','Aligned'],
        'mirror_value':['rw_marked','DistinctAxis','Not','hp_smul','MirrorReading','MirrorReading'],
        'mirror_exact':['rw_marked','DistinctAxis','forall','forall','Not','MirrorReading'],
        'mirror_examples':['rw_marked','DistinctAxis','forall','forall'],
        'reversal_laws':['rw_marked','DistinctAxis','forall','forall'],
        'reversal_from_datum':['datum'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected mirror inputs for '+name)
    require({ALIAS+'hs_form',NS+'CrossFraction'} <= edges[NS+'GramCross'] and
            {ALIAS+'hp_conjugate',ALIAS+'hp_coords',ALIAS+'hs_read'} <= edges[NS+'MirrorReading']
            and not by_name('MirrorReading') & {NS+'SymmetricRead',NS+'GramCross',NS+'SamePolar',
                NS+'WedgeEnergy',NS+'Critical',NS+'SplitAt'},'circular mirror measurement')
    require(NS+'fraction_domain' in edges[NS+'gram_domain'] and
            {NS+'cross_diagonal',NS+'gram_factor'} <= edges[NS+'gram_scale'] and
            NS+'fraction_scale' in edges[NS+'cross_diagonal'] and
            NS+'fraction_star' in edges[NS+'gram_transpose'] and
            {NS+'gram_transpose',NS+'gram_backward'} <= edges[NS+'gram_reverse'] and
            ALIAS+'hs_div_exact' in edges[NS+'gram_read'] and
            ALIAS+'hs_basis_read' in edges[NS+'gram_chart'] and
            {ALIAS+'hs_mirror_total',ALIAS+'hs_mirror_back',ALIAS+'hs_mirror_law',
              ALIAS+'hs_row_iff'} <= edges[NS+'gram_mirror'],'missing Gram transport')
    require({NS+'coordinate_scalar',NS+'polar_row_iff',NS+'mirror_factor'} <= edges[NS+'mirror_column']
            and NS+'transpose_ratio' in edges[NS+'mirror_factor']
            and {NS+'gram_unit',NS+'exact_column_iff',NS+'mirror_column'} <= edges[NS+'mirror_ray']
            and {ALIAS+'hp_norm',ALIAS+'hp_read_dot'} <= edges[NS+'exterior_energy']
            and {ALIAS+'hs_mirror_law',NS+'exterior_energy'} <= edges[NS+'mirror_energy']
            and {NS+'mirror_energy',NS+'mirror_ray'} <= edges[NS+'mirror_exact']
            and NS+'mirror_rescale' in edges[NS+'mirror_value'] and
            NS+'hs_projective' in edges[NS+'mirror_rescale'],'missing mirror quadrance proof')
    require({NS+'mirror_exists',NS+'mirror_exact',NS+'mirror_examples',NS+'mirror_value',
             NS+'gram_reverse',NS+'gram_mirror',ALIAS+'hs_reversing_rigid'} <= edges[NS+'reversal_laws']
            and {NS+'reversal_laws',ALIAS+'hs_member_rule'} <= edges[NS+'reversal_from_datum']
            and not args[NS+'reversal_model'] and ALIAS+'hs_response_exists' not in by_name('reversal_from_datum')
            and {NS+'reversal_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'reversal_model'],
            'missing signed reversal recovery')
    for name,expected in {
        'cycle_domain':['rw_marked','EdgeWord','forall'],
        'cycle_scale':['rw_marked','DistinctAxis','EdgeWord','forall'],
        'cycle_reverse':['rw_marked','DistinctAxis','EdgeWord','hs_reversal','forall','am_star'],
        'based_triangles':['rw_marked','DistinctAxis','EdgeWord','forall','forall','CycleProduct'],
        'cycle_norm':['rw_marked','DistinctAxis','EdgeWord','forall','CycleProduct'],
        'compact_holonomy':['rw_marked','DistinctAxis','forall','EdgeWord','CycleProduct'],
        'partner_holonomy':['rw_marked','DistinctAxis','forall','EdgeWord','forall','CycleProduct'],
        'ball_cycle':['rw_marked','EdgeWord','forall'],
        'compact_cycle':['rw_marked','EdgeWord'],
        'insertion_iff':['rw_marked','DistinctAxis','Not','MirrorReading'],
        'cycle_laws':['rw_marked','DistinctAxis','forall','forall'],
        'cycles_from_datum':['datum'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected cycle inputs for '+name)
    require({ALIAS+'hs_form',ALIAS+'am_mul'} <= edges[NS+'CycleEdge']
            and NS+'SnocEdge' in edges[NS+'EdgeWord'] and NS+'CycleEdge' in edges[NS+'CycleProduct']
            and not by_name('EdgeWord') & {NS+'CycleProduct',NS+'CycleEdge',NS+'GramCross',ALIAS+'hs_form'}
            and not by_name('CycleProduct') & {NS+'TriangleReturn',NS+'DiagonalRoot',NS+'Amplitude',NS+'GramCross'}
            and {NS+'CycleTriangle',NS+'GramCross'} <= edges[NS+'TriangleReturn']
            and NS+'TriangleReturn' in edges[NS+'MirrorInsertion']
            and not by_name('MirrorInsertion') & {NS+'MirrorReading',NS+'SamePolar',NS+'SymmetricRead',
                 NS+'Critical',NS+'CoefficientShift',ALIAS+'hs_read'},'circular cycle or insertion definition')
    require({NS+'cycle_edge_domain',NS+'word_lift'} <= edges[NS+'cycle_domain']
            and {NS+'cycle_edge_reverse',NS+'word_adjoint'} <= edges[NS+'cycle_reverse']
            and {NS+'word_compare',NS+'telescope_step'} <= edges[NS+'word_telescope']
            and {NS+'cycle_edge_scale',NS+'closed_telescope'} <= edges[NS+'cycle_descent']
            and {NS+'outgoing_factor',NS+'gram_factor'} <= edges[NS+'cycle_edge_scale']
            and NS+'cycle_descent' in edges[NS+'cycle_scale']
            and {NS+'word_zip',NS+'reindex_product',NS+'fan_positive',NS+'cycle_pair'} <= edges[NS+'based_triangles']
            and NS+'normalize' in edges[NS+'spoke_gauge'],'missing signed walk proof')
    require({NS+'word_zip',NS+'reindex_product',NS+'diagonal_root'} <= edges[NS+'root_product']
            and {NS+'root_product',NS+'amplitude_exists',NS+'amplitude_product',NS+'word_zip'} <=
                edges[NS+'normalized_word']
            and {NS+'word_map',ALIAS+'hs_cube_product',ALIAS+'hs_compact'} <= edges[NS+'word_cube']
            and {NS+'word_map',ALIAS+'hs_cube_product',ALIAS+'hs_partner'} <= edges[NS+'word_inverse_cube']
            and {NS+'word_cube',NS+'normalized_word',NS+'cycle_cleared',NS+'compact_entries'} <=
                edges[NS+'compact_holonomy']
            and {NS+'word_inverse_cube',NS+'normalized_word',NS+'cycle_cleared',NS+'partner_entries',
                 NS+'inverse_ratio'} <= edges[NS+'partner_holonomy'],'missing normalized kernel proof')
    require({NS+'cycle_amplitude',NS+'amplitude_pair',NS+'word_adjoint',NS+'word_zip'} <= edges[NS+'cycle_norm']
            and {NS+'triangle_cycle',NS+'cycle_norm'} <= edges[NS+'triangle_norm']
            and {NS+'triangle_norm',NS+'gram_unique',NS+'norm_unique'} <= edges[NS+'triangle_force']
            and {NS+'cycle_scale',NS+'triangle_cycle',NS+'cycle_pair'} <= edges[NS+'triangle_insert']
            and {NS+'triangle_force',NS+'triangle_insert',NS+'gram_unit',NS+'exact_column_iff',
                 ALIAS+'hs_reversed_read'} <= edges[NS+'mirror_triangle']
            and {NS+'mirror_triangle',NS+'mirror_value'} <= edges[NS+'insertion_iff'],
            'missing oriented triangle test')
    require({NS+'based_triangles',NS+'cycle_descent',NS+'cycle_reverse',NS+'insertion_iff',
             NS+'insertion_examples',NS+'compact_cycle',NS+'ball_cycle',NS+'compact_holonomy',
             NS+'partner_holonomy'} <= edges[NS+'cycle_laws']
            and {NS+'cycle_laws',ALIAS+'hs_member_rule'} <= edges[NS+'cycles_from_datum']
            and not args[NS+'cycle_model'] and ALIAS+'hs_response_exists' not in by_name('cycles_from_datum')
            and {NS+'cycles_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'cycle_model'],
            'missing cycle recovery')
    for name,expected in {
        'form_cauchy':['rw_marked','hs_pair','hs_pair','Not','hs_pair','hs_pair','am_mul','am_mul'],
        'ball_cauchy':['rw_marked','rball']+['hs_pair']*4+['am_mul']*2,
        'compact_cells':['rw_marked','forall']+['other']*4,
        'partner_cells':['rw_marked','forall','rball','rball']+['other']*4,
        'cell_trace':['rw_marked','DistinctAxis','CellBound','IntrinsicSum','IntrinsicSum'],
        'compact_packet':['rw_marked','NormAt'],
        'unit_orbit':['rw_marked','DistinctAxis','NormAt','NormAt'],
        'ball_minimum':['rw_marked','rball','rball','hs_read'],
        'ball_range':['rw_marked'],
        'compact_overlap':['rw_marked','DistinctAxis','forall','hs_read'],
        'partner_overlap':['rw_marked','DistinctAxis','forall','rball','rball','hs_read'],
        'bound_laws':['rw_marked','DistinctAxis','forall','forall'],
        'bounds_from_datum':['datum'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected bound inputs for '+name)
    require('Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum' in edges[NS+'TableGap']
            and not by_name('TableGap') & {NS+'CellBound',NS+'NormAt',ALIAS+'hs_pair',ALIAS+'am_star',
                 ALIAS+'am_mul',ALIAS+'ro_real_square',NS+'MirrorReading',NS+'CoefficientShift'},
            'circular table gap')
    for name,suppliers in {
        'form_cauchy':['hs_decompose','compact_square','drop_zero_iff'],
        'diagonal_offset':['plane_gap','plane_distance','norm_pair_axis'],
        'partner_trace':['plane_gap','plane_distance','partner_complement'],
        'ball_cauchy':['diagonal_offset','partner_trace'],
        'compact_cells':['form_cauchy','cube_loss','affine_multiple'],
        'partner_cells':['ball_cauchy','cube_loss','inverse_loss','partner_factor'],
        'diagonal_balance':['diagonal_offset'],
        'cell_trace':['diagonal_balance'],
        'table_gap':['cell_trace','gap_at'],
        'compact_packet':['form_cauchy','compact_disk'],
        'unit_orbit':['norm_mul','norm_zero','scalar_norm'],
        'ball_range':['ball_minimum','inverse_loss','norm_pair_axis'],
        'shell_value':['amplitude_reverse','amplitude_pair','gram_unique'],
        'compact_overlap':['shell_value','cube_amplitude','amplitude_unique'],
        'partner_overlap':['shell_value','cube_amplitude','ball_minimum','inverse_amplitude','amplitude_unique'],
        'bound_laws':['compact_packet','unit_orbit','ball_range','compact_cells','partner_cells',
                      'table_gap','compact_overlap','partner_overlap'],
    }.items():
        require({NS+s for s in suppliers}<=edges[NS+name],'missing bound proof for '+name)
    require({NS+'bound_laws',ALIAS+'hs_member_rule'} <= edges[NS+'bounds_from_datum']
            and not args[NS+'bound_model'] and
            not by_name('bounds_from_datum') & {ALIAS+'hs_response_exists','Nat',NS+'Critical'}
            and {NS+'bounds_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'bound_model'],
            'missing bound recovery')
    for name,expected in {
        'frame_complete':['rw_marked','ap_value','Not'],
        'frame_action':['rw_marked','forall','forall','PlaneFrame','PlaneFrame'],
        'frame_phase':['rw_marked','PlaneFrame','PlaneFrame'],
        'shell_orbit':['rw_marked','forall','forall','ap_value'],
        'shell_limit':['rw_marked','DistinctAxis'],
        'raw_scale':['rw_marked','DistinctAxis','forall','forall']+['other']*4+['am_mul']*2,
        'companion':['rw_marked','ap_value','NormAt'],
        'turn_build':['rw_marked','forall','forall','CarriedFrame'],
        'turn_regenerate':['rw_marked','forall','forall','CarriedFrame','FrameTurn','other'],
        'frame_square':['rw_marked','forall','forall','CarriedFrame','FrameTurn'],
        'frame_hamiltonian':['rw_marked','forall','forall','CarriedFrame','FrameTurn','Turn'],
        'section_pull':['TableAction','KeepsDomain','SectionSpan'],
        'history_pull':['rw_marked']+['forall']*3+['KeepsDomain','JointPower','CarriedFrame','FrameTurn','forall'],
        'event_cycle':['rw_marked']+['forall']*3+['KeepsDomain','CarriedFrame','FrameTurn','forall'],
        'frame_marker':['rw_marked','DistinctAxis','forall','forall','CarriedFrame','FrameTurn'],
        'frame_laws':['rw_marked','DistinctAxis','forall','forall'],
        'frames_from_datum':['datum'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected frame inputs for '+name)
    for name,suppliers in {
        'raw_scale':['raw_cube_match','raw_recip_scale'],
        'raw_cube_match':['raw_radius'],
        'raw_radius':['raw_product'],
        'shell_limit':['shell_tolerance','shell_radius'],
        'shell_orbit':['frame_complete','frame_action'],
        'frame_action':['frame_pair','frame_expansion'],
        'frame_expansion':['frame_sum_read','frame_separates'],
        'fix_classify':['frame_phase','fix_unique'],
        'fix_realize':['frame_action_unique','frame_twist','frame_action'],
        'companion_unique':['frame_separates'],
        'turn_build':['frame_action','carried_next'],
        'turn_regenerate':['carried_next','turn_unique','action_opposite'],
        'frame_square':['frame_action_unique','action_chain','action_opposite'],
        'frame_skew':['frame_square'],
        'frame_hamiltonian':['frame_square','action_chain','turn_star'],
        'section_pull':['section_image','section_graph'],
        'section_image':['section_column','section_scale','section_add'],
        'FrameEvent':['CarriedFrame','FrameTurn','SectionMove'],
        'event_iff':['turn_unique','companion_unique'],
        'history_iff':['event_iff','turn_regenerate','section_pull'],
        'history_pull':['power_action','history_iff','section_pull'],
        'history_four':['history_iff','four_power','four_rows'],
        'event_cycle':['event_closed','history_four','frame_four'],
        'event_laws':['history_pull','history_four','event_cycle'],
        'frame_marker':['marker_detect','shell_tolerance','partner_cells','compact_cells'],
        'shared_frame':['raw_scale','shell_limit','shell_laws','shell_orbit','fix_classify',
                        'fix_compose','fix_realize','frame_origin'],
        'frame_return':['turn_build','turn_regenerate','event_laws','frame_marker',
                        'frame_square','frame_skew','frame_hamiltonian','action_ball'],
        'frame_laws':['companion','frame_return','shared_frame','value_laws','turn_exists'],
    }.items():
        require({NS+s for s in suppliers}<=edges[NS+name],'missing frame proof for '+name)
    require(not by_name('FrameEvent') & {NS+n for n in ('EventLaws','ReturnLaws','FourEvents',
            'JointPower','SectionPull','frame_square','history_four','FrameLaws','Turn','Critical')}
            and not by_name('JointPower') & {NS+'FrameEvent',NS+'FourEvents','Nat'},
            'recurrence built into event or iteration')
    require(len(args[NS+'frames_from_datum'])==3 and not args[NS+'frame_model'] and
            {NS+'frame_laws',ALIAS+'hs_member_rule'} <= edges[NS+'frames_from_datum'] and
            not by_name('frames_from_datum') & {ALIAS+'hs_response_exists','Nat',NS+'Critical'} and
            {NS+'frames_from_datum',ALIAS+'hs_response_exists'} <= edges[NS+'frame_model'],
            'missing frame recovery')
    # First recover the exponent without using the old kernels. Only then
    # compare the backward determinant with the occupied tables.
    chart_inputs={
        'tilt_basis':['rw_marked','hs_pair','Tilt','Tilt'],
        'column_power':['rw_marked','IntrinsicSum','IntrinsicSum','hs_pair'],
        'determinant_exponent':['rw_marked','DistinctAxis','IntrinsicSum','IntrinsicSum'],
        'area_selection':['rw_marked','DistinctAxis'],
        'area_from_datum':['datum'],
        'response_remainder':['rw_marked','hs_pair','am_mul','FirstResponse','SignedProbe',
            'am_mul','IntrinsicSum','am_mul','IntrinsicSum','hs_pair']+['am_mul']*4,
        'metric_density':['rw_marked','hs_pair','ro_positive'],
        'radial_density':['rw_marked','DistinctAxis','forall','forall'],
        'tower_laws':['rw_marked','DistinctAxis','forall'],
        'weight_word':['rw_marked','DistinctAxis','forall','EdgeWord','rc_count','other'],
        'height_source_select':['rw_at','OrbitSource','Agree'],
        'height_unit_test':['rw_at','OrbitSource'],
        'axis_height_single':[], 'height_frame_iff':[], 'height_presentation_iff':[],
        'height_presentation_from_datum':['datum'], 'height_presentation_closure':['datum'],
        'axis_height_model':[], 'chart_from_height':['AxisHeight'],
        'chart_laws':['rw_marked','DistinctAxis','forall','forall'],
        'chart_return_from_datum':['datum'], 'chart_model':[],
    }
    chart_proofs={
        'column_power':['tilt_basis','area_scale_right'],
        'determinant_exponent':['column_power'],
        'area_weight':['column_power'],
        'area_selection':['area_weight','determinant_exponent'],
        'area_from_datum':['area_selection'],
        'response_iff':['metric_solve','metric_chart'],
        'response_remainder':['chart_base_sum','response_iff','signed_scale'],
        'metric_det':['back_area','metric_solve'],
        'radial_density':['radial_normalization','determinant_faces','partner_density','response_det'],
        'tower_laws':['weight_add','weight_lift','weight_amplitude_add','weight_norm','weight_word'],
        'weight_word':['word_map','word_single','weight_lift'],
        'height_source_select':['height_anchor_off'],
        'height_unit_test':['height_source_select','height_return'],
        'height_frame_iff':['axis_height_single','height_source_select'],
        'height_presentation_iff':['height_presentation_from_datum','height_presentation_recover'],
        'chart_from_height':['axis_height_single','chart_laws'],
        'chart_laws':['area_agreement','area_selection','radial_density','tower_laws','tower_bases',
                      'metric_density','response_domain','metric_inverse_area'],
        'chart_return_from_datum':['area_agreement','chart_laws','height_presentation_iff'],
        'chart_model':['chart_return_from_datum'],
    }
    if not native:
        chart_inputs.update({
            'compact_match':['rw_marked','DistinctAxis','forall'],
            'marker_density':['rw_marked','DistinctAxis','forall','forall','EnergyMarker','EnergyMarker'],
            'density_label_iff':['rw_marked','DistinctAxis','forall'],
            'density_laws':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'density_from_datum':['datum'], 'density_model':[],
            'axis_marker':['rw_marked','EnergyMarker'],
            'transverse_metric':['rw_marked','hs_pair','Not','ap_value'],
            'transverse_ricci':['rw_marked','hs_pair','Not','ap_value','IntrinsicSum','IntrinsicSum','hs_sign'],
            'marker_shift':['rw_marked','EnergyMarker','EnergyMarker','hs_pair','hs_pair','IntrinsicSum','hs_sign'],
            'transverse_gap':['rw_marked','EnergyMarker','EnergyMarker','hs_pair','hs_pair',
                              'hs_sign','am_mul','am_mul','am_mul','IntrinsicSum','IntrinsicSum','am_mul'],
            'marker_denominator':['rw_marked','EnergyMarker','hs_pair'],
            'marker_reading':['rw_marked','EnergyMarker','ap_value'],
            'transverse_order':['rw_marked','DistinctAxis','EnergyMarker','EnergyMarker','ap_value',
                                'ap_value','RicciTensor','RicciTensor'],
            'transverse_laws':['rw_marked','DistinctAxis','forall','forall','Turn'],
            'transverse_from_datum':['datum'], 'transverse_model':[],
        })
        chart_proofs.update({
            'compact_match':['determinant_faces','metric_inverse_area','response_det','radial_density'],
            'marker_density':['compact_match','partner_density','shell_orbit','marker_orbit'],
            'density_label_iff':['compact_match'],
            'density_laws':['chart_laws','marker_laws','marker_density','label_laws',
                            'density_label_iff','bound_examples'],
            'density_from_datum':['density_laws','turn_exists'],
            'density_model':['density_from_datum'],
            'axis_marker':['norm_pair_axis','shell_equations'],
            'transverse_metric':['response_iff','trace_basis'],
            'transverse_ricci':['transverse_metric','ricci_factor'],
            'marker_shift':['trace_sign_sum','defect_assoc'],
            'transverse_gap':['marker_shift','signed_product_cancel'],
            'marker_reading':['marker_denominator','transverse_ricci'],
            'transverse_order':['marker_denominator','transverse_ricci','transverse_gap',
                                'marker_orbit','defect_order','divide_axis'],
            'transverse_laws':['axis_marker','marker_laws','marker_reading','marker_density','transverse_order'],
            'transverse_from_datum':['turn_exists','transverse_laws'],
            'transverse_model':['transverse_from_datum'],
        })
        require(NS+'FirstResponse' in by_name('DensityLabel') and
                not by_name('DensityLabel') & {NS+'CompactLabel',NS+'MirrorInsertion',NS+'Critical',
                    NS+'CoefficientShift',ALIAS+'ac_compact',NS+'ChartBack',NS+'EnergyMarker'},
                'answer built into density test')
    for name,expected in chart_inputs.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected chart inputs for '+name)
    for name,needed in chart_proofs.items():
        require({NS+s for s in needed} <= edges[NS+name],'missing chart proof for '+name)
    require(not {v.split('.')[-1] for v in by_name('area_from_datum')} &
            {'ac_compact','ac_partner','ac_shift','rax_solution','hs_cube','HeightTable',
             'hs_exact_criterion','hs_response_exists','Nat'}, 'circular power selection')
    for name in ('AreaCompact','AreaPartner','FirstResponse','ChartBack'):
        require(not {v.split('.')[-1] for v in by_name(name)} & {'rpow_at','hs_cube','ac_shift',
                'ac_compact','ac_partner','WeightAt','rax_solution'},'power built into '+name)
    require(not by_name('FirstResponse') & {NS+'ChartBack',NS+'Tilt',NS+'ChartMetric',NS+'PlaneDet'},
            'inverse built into first response')
    for name,model in [('chart_return_from_datum','chart_model'),
                       ('height_presentation_closure','axis_height_model')] + (
                       [] if native else [('density_from_datum','density_model'),('transverse_from_datum','transverse_model')]):
        require(len(args[NS+name])==3 and not args[NS+model] and
                ALIAS+'hs_member_rule' in edges[NS+name] and
                ALIAS+'hs_response_exists' in edges[NS+model] and
                not by_name(name) & {NS+'Critical',ALIAS+'hs_response_exists','Nat'},
                'invalid chart recovery '+name)
    # The first trace at the origin determines its own coefficient
    # before any appeal to powers, areas, tables or a closed example.
    for name,expected in {
        'tangent_adjoint':['rw_marked','TangentPair','TangentPair'],
        'tangent_positive':['rw_marked','hs_pair','ro_positive','Not','TangentPair'],
        'positive_chart_iff':['rw_marked','hs_pair'],
        'chart_faces':['rw_marked'],
        'variation_total':['rw_marked'],
        'variation_remainder':['rw_marked','IntrinsicSum','ChartBack','BackVariation',
            'SignedProbe','SignedProbe','am_mul','am_mul','IntrinsicSum','ChartBack'],
        'connection_total':['rw_marked','hs_pair','Not'],
        'connection_cleared':['rw_marked','hs_pair','ConnectionRead','SignedProbe','SignedProbe','am_mul'],
        'connection_secant':['rw_marked','CurvatureStep','IntrinsicSum','hs_pair','ConnectionRead',
            'ConnectionRead','hs_pair','IntrinsicSum','am_mul'],
        'curvature_total':['rw_marked','hs_pair','Not'],
        'curvature_operator':['rw_marked','FirstResponse','FirstResponse','SignedProbe','SignedProbe'],
        'curvature_rank':['rw_marked','FirstResponse'],
        'curvature_tensor':['rw_marked'],
        'tensor_total':['rw_marked','hs_pair','Not'],
        'tensor_section':['rw_marked','hs_pair','ro_positive','Not','TangentPair','am_mul','IntrinsicSum'],
        'tensor_bisection':['rw_marked']+['TangentPair']*3,
        'ricci_contract':['rw_marked'],
        'ricci_tensor':['rw_marked','TangentPair','IntrinsicSum','IntrinsicSum'],
        'scalar_tensor':['rw_marked','hs_pair','Not']+['IntrinsicSum']*3,
        'scalar_regular':['rw_marked'],
        'scalar_face':['rw_marked','ScalarTensor','ScalarTensor'],
        'ricci_weight':['rw_marked','DistinctAxis','IntrinsicSum','IntrinsicSum'],
        'curvature_weight':['rw_marked','DistinctAxis'],
        'ricci_match':['rw_marked','FirstResponse','ap_value'],
        'ricci_columns':['rw_marked'],
        'ricci_back':['rw_marked'],
        'curvature_laws':['rw_marked','DistinctAxis'],
        'ricci_reconstruct':['hs_shared'],
        'curvature_return_iff':[], 'curvature_model':[],
        'ricci_from_datum':['datum'], 'curvature_from_datum':['datum'], 'curvature_closure':['datum'],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected curvature premises for '+name)
    for name,needed in {
        'tangent_adjoint':['tangent_formula'],
        'tangent_positive':['tangent_ball','tangent_compact'],
        'positive_chart_iff':['normal_direction','normal_read','tangent_positive','tangent_total'],
        'chart_faces':['positive_chart_iff'],
        'variation_remainder':['tilt_increment','chart_base_sum'],
        'connection_cleared':['tilt_read','signed_scale'],
        'connection_total':['metric_solve','variation_total'],
        'connection_secant':['connection_cleared','connection_unique','second_base_sum','blend_sum'],
        'curvature_total':['connection_total','divide_vector'],
        'curvature_build':['response_probed','connection_divide','connection_total'],
        'curvature_operator':['curvature_build','curvature_unique'],
        'curvature_rank':['curvature_operator','response_linear'],
        'curvature_evaluate':['curvature_operator','response_linear','trace_sign_sum'],
        'curvature_tensor':['curvature_evaluate','curvature_total','tangent_total'],
        'tensor_bisection':['space_bisection','curvature_tensor'],
        'tensor_section':['space_section','curvature_tensor'],
        'space_bisection':['tangent_adjoint'],
        'space_section':['space_bisection','tangent_positive'],
        'trace_rank':['trace_columns'],
        'ricci_read':['trace_rank'],
        'ricci_contract':['ricci_image','curvature_rank'],
        'ricci_tensor':['ricci_contract','ricci_signed'],
        'scalar_contract':['ricci_contract'],
        'scalar_tensor':['scalar_contract','scalar_read'],
        'scalar_face':['scalar_tensor','scalar_regular'],
        'ricci_weight':['tangent_origin','ricci_tensor'],
        'ricci_from_datum':['ricci_weight'],
        'curvature_weight':['ricci_weight','area_selection'],
        'ricci_match':['ricci_factor','response_origin'],
        'ricci_columns':['ricci_match','frame_separates'],
        'ricci_back':['ricci_columns','ricci_total','ricci_contract'],
        'ricci_area':['ricci_back'],
        'ricci_tables':['ricci_area','area_agreement'],
        'ricci_reconstruct':['ricci_tables','curvature_laws','chart_laws'],
        'curvature_laws':['chart_faces','curvature_tensor','curvature_weight','ricci_back','scalar_face',
                          'tensor_unique','tensor_total','tensor_section','tensor_bisection'],
        'curvature_from_datum':['curvature_laws','chart_laws','ricci_tables'],
        'curvature_closure':['curvature_from_datum','curvature_return_iff','ricci_reconstruct'],
        'curvature_model':['curvature_closure','curvature_from_datum'],
    }.items():
        require({NS+s for s in needed}<=edges[NS+name],'missing curvature proof for '+name)
    require(not {n.split('.')[-1] for n in by_name('ricci_from_datum')} &
            {'AreaSelection','AreaCompact','hs_cube','PlaneDet','rpow_at','rc_count','HeightTable',
             'ac_compact','ac_partner','hs_exact_criterion','rax_solution','hs_response_exists','Nat'},
            'circular Ricci coefficient')
    require(not {n.split('.')[-1] for n in by_name('PositiveChart')} & {'rball','hs_ball','ChartMetric'},
            'domain assumed in positivity')
    require(not by_name('ScalarTensor') & {NS+n for n in ('RicciRead','ScalarRead','SpaceValue',
                'CurvatureLaws','PlaneTrace','CurvatureImage')} and
            {NS+n for n in ('RicciTensor','CurvatureTensor','CurvatureStep','ConnectionRead',
                'BackVariation','FirstResponse')}<=by_name('ScalarTensor'),
            'curvature formula built into contraction')
    require(not by_name('RicciBack') & {NS+'AreaCompact',NS+'PlaneDet',NS+'RicciRead',
                ALIAS+'ac_compact',ALIAS+'ac_partner'} and
            {NS+'RicciMatch',NS+'RicciTensor'}<=by_name('RicciBack') and
            NS+'ChartBack' not in edges[NS+'RicciBack'],
            'inverse columns assumed in comparison')
    for name in ('curvature_closure','curvature_from_datum','ricci_from_datum'):
        require(len(args[NS+name])==3 and not by_name(name) & {ALIAS+'hs_response_exists','Nat',NS+'Critical'},
                'unexpected model dependence in '+name)
    require(not args[NS+'curvature_model'] and ALIAS+'hs_response_exists' in edges[NS+'curvature_model'] and
            {ALIAS+'hs_member_read',ALIAS+'hs_shared_recover'}<=edges[NS+'curvature_return_iff'] and
            {ALIAS+'hs_member_rule',ALIAS+'hs_member_read'}<=edges[NS+'curvature_closure'],
            'missing curvature recovery')
    # The two lifts are independent. Neither comparison of their magnitudes
    # nor an exact common action is an input to the existence theorem.
    moves=['hs_preserves']*2+['ChartLift']*2+['NormAt']*2
    raw=['rw_marked','forall','forall']
    exact=['rw_marked','DistinctAxis','forall','forall']
    motion_inputs={
        'chart_action_iff':raw+['hs_preserves','hs_defined'],
        'dual_stabilizer':['rw_marked','hs_preserves','hs_defined'],
        'common_factor':['rw_marked']+moves,
        'paired_move_iff':raw, 'chart_example':raw, 'lift_table_iff':raw,
        'transport_laws':exact, 'automorphy_laws':exact,
        'chart_kernel_word':exact+['EdgeWord','forall'],
        'automorphy_shared':['hs_shared'], 'automorphy_from_datum':['datum'], 'automorphy_model':[],
    }
    motion_proofs={
        'full_fixes_origin':['carrier_read','infinity_preimage'],
        'fixed_action':['fixed_phase','phase_pair'],
        'dual_stabilizer':['dual_fixed','other_form','fixed_phase'],
        'chart_action_iff':['fixed_action','full_fixes_origin'],
        'lift_table_iff':['unit_lift','fixed_action'],
        'chart_example':['moving_pole','chart_moving_loss','signed_orbit'],
        'common_factor':['signed_diagonal_sum','lift_diagonal'],
        'paired_move_iff':['common_factor_action','unit_lift'],
        'chart_compact':['chart_entry','compact_cubic','endpoint_weights'],
        'chart_partner':['ball_lift_iff','inverse_entry','partner_cubic','endpoint_weights'],
        'chart_kernel_word':['chart_plus_word','chart_minus_word','compact_base_weight','partner_inverse_weight'],
        'chart_cycle':['chart_word','automorphy_cycle'],
        'transport_laws':['lift_cocycle_iff','chart_cross','chart_cycle','chart_kernel_word'],
        'automorphy_laws':['paired_move_iff','dual_stabilizer','chart_action_iff','transport_laws'],
        'automorphy_shared':['automorphy_laws'],
        'automorphy_from_datum':['automorphy_shared'], 'automorphy_model':['automorphy_from_datum'],
    }
    recoveries=['automorphy']
    if not native:
        markers=['EnergyMarker']*2
        motion_inputs.update({
            'short_mirror':['rw_marked']+['IntrinsicSum']*3+['ap_value','IntrinsicSum','ro_positive'],
            'compact_commute':['rw_marked','DistinctAxis','hs_read'],
            'mirror_projection_test':exact[:3]+['hs_mirror'],
            'defect_pair_point':['rw_marked','Aligned','Not','Aligned','Aligned'],
            'pair_compact_iff':exact[:3]+['Aligned','Not','DefectPairPoint'],
            'defect_projector_laws':exact+['Turn'],
            'defect_projector_from_datum':['datum'], 'defect_projector_model':[],
            'reciprocal_axis':['rw_marked','Not','NormAt','Aligned','am_mul'],
            'reciprocal_polar':['rw_marked','hp_coords','hp_coords'],
            'reciprocal_pair':['rw_marked','IntrinsicSum','IntrinsicSum','hp_coords','hp_coords','Exists','Exists'],
            'reciprocal_projectors':['rw_marked','DistinctAxis','IntrinsicSum','IntrinsicSum','Not','Not',
                                     'NormAt','NormAt','Aligned','Aligned','am_mul','am_mul'],
            'reciprocal_deletion':exact+['Not','NormAt','Not','Not','Aligned','am_mul','Aligned','Not'],
            'reciprocal_laws':exact+['Turn'],
            'reciprocal_from_datum':['datum'], 'reciprocal_model':[],
            'marker_motions':['rw_marked']+markers,
            'marker_factor_unique':['rw_marked','DistinctAxis','EnergyMarker']+moves,
            'factor_order':['rw_marked']+markers+moves,
            'marker_transport':exact+markers+moves,
            'marker_factor_laws':exact+['Turn'],
            'marker_factor_from_datum':['datum'], 'marker_factor_model':[],
        })
        motion_proofs.update({
            'compact_commute':['bracket_spread','orthogonal_commute','equal_line_commute','commuting_trace_zero'],
            'mirror_projection_test':['compact_commute','projector_pair_trace','gram_unit','label_unit'],
            'pair_compact_iff':['mirror_value','label_unit','label_iff'],
            'defect_projector_laws':['projector_laws','marker_factor_laws','label_laws','defect_pair_point',
                                     'pair_compact_iff','mirror_projection_test','short_mirror'],
            'defect_projector_from_datum':['defect_projector_laws'], 'defect_projector_model':['defect_projector_from_datum'],
            'reciprocal_pair':['three_positive','reciprocal_polar'],
            'reciprocal_projectors':['reciprocal_axis','reciprocal_pair','compact_commute','projector_pair_trace','exact_column_iff'],
            'reciprocal_deletion':['deletion_data','deletion_joint'],
            'reciprocal_laws':['defect_projector_laws','two_five','reciprocal_projectors','reciprocal_deletion'],
            'reciprocal_from_datum':['reciprocal_laws'], 'reciprocal_model':['reciprocal_from_datum'],
            'factor_difference':['marker_shift'],
            'factor_order':['factor_difference','lift_diagonal'],
            'marker_motions':['signed_orbit','chart_factor_axis'],
            'marker_factor_unique':['lift_diagonal','marker_denominator'],
            'marker_transport':['factor_order','common_factor','paired_move_iff','marker_density','marker_orbit'],
            'marker_factor_laws':['automorphy_laws','transverse_laws','marker_motions','marker_transport','marker_factor_unique'],
            'marker_factor_from_datum':['marker_factor_laws'], 'marker_factor_model':['marker_factor_from_datum'],
        })
        recoveries.extend(['marker_factor','defect_projector','reciprocal'])
    for name,expected in motion_inputs.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected motion inputs for '+name)
    for name,needed in motion_proofs.items():
        require({NS+s for s in needed}<=edges[NS+name],'missing motion proof for '+name)
    require({NS+'ChartLift',NS+'NormAt'}<=edges[NS+'PairedMove'] and
            not {v.split('.')[-1] for v in by_name('PairedMove')} &
            {'TableAction','shell_orbit','common_factor','DensityMatch','hs_response_exists','Critical'},
            'answer built into the two lifts')
    for stem in recoveries:
        name=stem+'_from_datum'
        model=NS+stem+'_model'
        require(len(args[NS+name])==3 and not args[model] and
                ALIAS+'hs_member_rule' in edges[NS+name] and ALIAS+'hs_response_exists' in edges[model] and
                not by_name(name) & {NS+'Critical',ALIAS+'hs_response_exists','Nat'},
                'invalid motion recovery '+name)
    # The projector is built by orthogonal decomposition and trace is
    # evaluated on three basis columns. Pair and cycle readings, as well
    # as the cubic polynomial, must enter only in the comparison proofs.
    basic=['rw_marked']
    separated=basic+['DistinctAxis']
    diag=['hs_form','Not']
    sums=['IntrinsicSum']*2
    for name,expected in {
        'gram_triangle_total':basic+['Aligned']*3+['Not']*3,
        'gram_triangle_identity':basic+['GramTriangle'],
        'gram_triangle_compare':basic+['GramTriangle']*2+['SameRow']*3+['am_star']*2+sums,
        'gram_characteristic':basic+['GramTriangle','am_star','Aligned'],
        'gram_specialization':separated+['GramTriangle']+['Exists']*3,
        'gram_constant':separated+['GramNormalized','IntrinsicSum'],
        'phase_witness':basic, 'phase_example':separated, 'phase_disjoint':separated,
        'gram_laws':exact, 'gram_from_datum':['datum'], 'gram_model':[],
        'projector_total':basic+diag+['Aligned'],
        'projector_idempotent':basic+['Projector'],
        'projector_adjoint':basic+['Projector']*2,
        'projector_descent':basic+['hs_smul','Not'],
        'dyad_trace':separated+['Dyad'],
        'projector_trace':separated+diag,
        'projection_dyad':basic+['forall','forall','ProjectionProduct'],
        'projection_trace':separated+['forall','forall','ProjectionProduct'],
        'projection_cycle':separated+['forall','forall','ProjectionProduct'],
        'projector_pair_trace':separated+['GramCross'],
        'projector_loop_trace':separated+['GramLoop'],
        'center_unique':separated+sums, 'center_test':separated+diag+['Aligned']+sums,
        'centered_pair_trace':separated+sums+['am_mul','GramCross'],
        'turned_skew':basic+['am_star','Turn']+['TurnProjection']*2+['hs_form']*2,
        'commutator_square':separated+['GramCross','am_mul','CarrierTrace'],
        'bracket_spread':separated+['hs_read'], 'bracket_reading':separated+['hs_read'],
        'center_laws':separated+['Turn'], 'projector_laws':exact+['Turn'],
        'projector_from_datum':['datum'], 'projector_model':[],
    }.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected Gram or projection inputs for '+name)
    for name,needed in {
        'gram_triangle_total':['gram_normalized_total','gram_ratio_pair'],
        'gram_triangle_identity':['gram_det_expand','gram_pair_product','gram_loop_adjoint'],
        'gram_triangle_compare':['gram_triangle_identity'],
        'gram_normalized_at':['gram_det_scale'],
        'gram_characteristic_value':['centered_cubic','gram_pair_product','gram_loop_adjoint'],
        'gram_characteristic':['gram_characteristic_value','gram_characteristic_total','rank_cubic_compare'],
        'gram_cubic_gauge':['gram_triangle_gauge','gram_characteristic'],
        'gram_specialization':['gram_unit_matrix','gram_characteristic_at','gram_triangle_gauge','gram_characteristic'],
        'phase_example':['phase_witness','phase_read','gram_triangle_compare'],
        'phase_cubic':['phase_example','gram_characteristic','rank_cubic_compare'],
        'phase_disjoint':['phase_cubic','gram_characteristic_single'],
        'gram_laws':['cycle_laws','gram_normalized_at','gram_cubic_gauge','phase_disjoint','gram_specialization','gram_constant'],
        'projector_total':['projector_drop'], 'projector_idempotent':['projector_fixed'],
        'dyad_trace':['carrier_trace_total','dyad_diagonal'],
        'projector_trace':['dyad_trace','projector_dyad','gram_ratio_at'],
        'projection_dyad':['dyad_step','projector_contract','projector_dyad'],
        'projection_trace':['projection_dyad','dyad_trace'],
        'projection_cycle':['projection_trace','gram_ratio_cycle'],
        'projector_pair_trace':['dyad_close','dyad_next','dyad_seed','gram_pair_product'],
        'center_test':['projector_trace','scalar_triple','carrier_diff_trace'],
        'turned_trace':['centered_trace','carrier_scaled_trace'],
        'centered_pair_value':['carrier_diff_before','carrier_diff_after','projector_pair_trace','centered_trace'],
        'commutator_square':['projector_four','bracket_split','carrier_diff_after','gram_pair_product'],
        'bracket_cancel':['commutator_square'], 'bracket_spread':['bracket_trace_total','bracket_cancel'],
        'center_laws':['center_unique','center_test','turned_trace','turned_skew','projector_covariance','centered_covariance'],
        'projector_laws':['gram_laws','automorphy_laws','center_laws','word_projection','projection_trace',
                          'projection_product_gauge','bracket_reading','bracket_spread','centered_pair_trace'],
    }.items():
        require({NS+s for s in needed}<=edges[NS+name],'missing Gram or projection proof for '+name)
    for name,banned in {
        'Projector':['CarrierTrace','GramCross','OutgoingRatio','CycleEdge','hs_read'],
        'CarrierTrace':['Projector','Dyad','CycleProduct','OutgoingRatio','hs_form'],
        'ProjectionProduct':['CarrierTrace','Dyad','CycleEdge','OutgoingRatio','GramLoop'],
        'BracketSpread':['GramCross','hs_read','OutgoingRatio','CycleEdge'],
        'GramNormalized':['GramLoop','GramCross','RankCubic','GramCharacteristic'],
        'GramCharacteristic':['GramTriangle','GramLoop','RankCubic'],
        'RankCubic':['hp_det','GramCharacteristic','CenteredDet'],
    }.items():
        require(not {v.split('.')[-1] for v in by_name(name)} & set(banned),
                'comparison built into '+name)
    # Keep the compact norm test and the finite packet identities independent
    # of spectral input. Recovery must construct both deletion examples.
    packet=separated+['IndexSum']
    herm=packet+['HermitianEntries']
    actions=herm+['forall','forall','IndexAction','IndexAction']
    powers=packet+['forall','forall','IndexPower']
    operator_inputs={
        'band_laws':separated,'band_from_datum':['datum'],'band_model':[],
        'weight_descent':basic+['SixCounts','Whole'],'sixth_pair':basic,
        'rank_read_lock':basic+['hp_det','hp_minor','RankRead'],
        'grid_laws':separated,'grid_size_laws':separated,'band_sum_laws':separated,'tensor_laws':separated,
        'operator_laws':exact+['Turn'],'operator_from_datum':['datum'],'operator_model':[],
        'oblique_reading':separated+['hs_read','Not'],
        'oblique_criterion':basic+diag,'oblique_self':basic+diag,'oblique_adjoint':basic,
        'oblique_norm_trace':separated+['hs_read','Not'],
        'oblique_skew_square':separated+['hs_read','Not','am_mul','CarrierTrace'],
        'oblique_excess':basic+['hs_read','am_mul'],
        'index_laws':separated,'index_exchange':packet+['IndexSum'],
        'hermitian_action':actions,
        'hermitian_eigen':herm+['forall','Exists','IndexAction','forall'],
        'hermitian_orthogonal':actions+['forall','forall','Exists','Not'],
        'index_power_hermitian':powers+['other']*4,'index_power_real':powers+['other'],
        'index_walk_trace':packet+['forall','IndexPower'],
        'index_normalized_trace':packet+['forall']*3+['IndexPower','WalkRoutes'],
        'index_newton':packet+['forall','other','am_mul','other','PairFold','IntrinsicSum'],
        'index_newton_total':packet+['forall'],
    }
    operator_proofs={
        'band_laws':['grid_laws','grid_size_laws','band_sum_laws','tensor_laws','sixth_pair',
                     'sixth_distinct','sixth_list','weight_descent','weight_compensate','band_parity',
                     'weight_value_total','weight_value_unique','weight_value_sum','weight_value_inverse',
                     'rank_embed','rank_read_total','rank_read_lock'],
        'weight_descent':['sixth_pair','weight_trivial_of_multiple'],
        'band_parity':['band_read','weight_descent'],
        'operator_laws':['projector_laws','index_laws','oblique_reading','oblique_adjoint','oblique_self'],
        'oblique_reading':['oblique_criterion','oblique_excess','oblique_adjoint','oblique_skew_zero',
                           'oblique_skew_square','oblique_norm_trace','exact_column_iff'],
        'oblique_criterion':['oblique_contractive','oblique_one_test','oblique_self'],
        'oblique_norm_trace':['dyad_pair_trace','oblique_dyad'],
        'oblique_excess':['hs_drop','hs_projection','compact_square'],
        'index_laws':['hermitian_action','hermitian_eigen','hermitian_orthogonal','index_power_real',
                      'index_newton_total','index_normalized_trace','index_walk_trace','normalized_cross',
                      'normalized_phase'],
        'hermitian_action':['matrix_left','matrix_right'],'matrix_right':['index_exchange'],
        'hermitian_eigen':['hermitian_action','index_real_eigen'],
        'index_walk_trace':['index_walk_weight'],'index_normalized_trace':['index_route_trace','index_normalized_word'],
        'index_power_hermitian':['index_power_commute','index_product_adjoint'],
        'index_power_real':['index_power_hermitian','index_trace_real'],
        'index_newton_total':['index_newton','pair_fold_total'],
        'index_newton':['minor_twice','index_diagonal_square'],
    }
    if not native:
        operator_inputs.update({
            'interval_laws':exact+['Turn'],'interval_from_datum':['datum'],'interval_model':[],
            'interval_roots':basic+['Aligned','Aligned'],
            'interval_coefficient':exact+['ro_positive','Aligned','Not','Aligned'],
            'product_adjoint_laws':separated,'product_adjoint_read':separated+['hs_read','Not'],
            'product_self_iff':basic+['hs_form','Not','hs_form','Not'],
            'self_comparison':separated+['NegativeExample'],
            'quarter_closed':separated+['Turn','am_star','QuarterPath','QuarterClosed'],
            'quarter_pair':separated+['Turn','am_star','am_star','QuarterPair'],
            'quarter_gram':basic+['Turn','am_star','am_star','am_mul','am_mul'],
            'quarter_action':basic+['am_star','am_star','QuarterGram','Aligned','Aligned','QuarterPair'],
            'quarter_laws':separated+['Turn'],'quarter_trace_laws':separated+['Turn'],
            'positive_return':exact+['Turn'],'positive_return_from_datum':['datum'],'positive_return_model':[],
            'deletion_operator_laws':exact+['Turn'],'deletion_operator_from_datum':['datum'],
            'deletion_operator_model':[],'oblique_unit_iff':separated+['Not'],
            'positive_example':separated+['ReciprocalLaws'],'negative_example':separated+['ReciprocalLaws'],
            'negative_split':separated+['IntrinsicSum','ro_positive','Not','SplitDeletion'],
        })
        operator_proofs.update({
            'interval_laws':['deletion_operator_laws','interval_roots','interval_coefficient',
                             'interval_joint_excess','reciprocal_projectors','oblique_unit_iff'],
            'product_adjoint_read':['projector_self','product_adjoint','product_self_iff','compact_commute',
                                    'oblique_self','product_oblique_scale','product_read_real'],
            'self_comparison':['product_adjoint_laws'],
            'quarter_laws':['quarter_closed','quarter_pair','quarter_gram','quarter_action','quarter_root'],
            'quarter_trace_laws':['quarter_root','quarter_gram','quarter_shift'],
            'positive_return':['frame_laws','band_laws','quarter_laws','quarter_trace_laws','interval_laws','product_adjoint_laws',
                               'self_comparison','trace_energy','trace_negative','trace_line'],
            'positive_return_from_datum':['positive_return'],'positive_return_model':['positive_return_from_datum'],
            'negative_split':['split_real','deleted_live'],
            'oblique_unit_iff':['oblique_reading','compact_commute'],
            'positive_example':['oblique_unit_iff'],'negative_example':['oblique_unit_iff','negative_split'],
            'deletion_operator_laws':['operator_laws','reciprocal_laws','oblique_unit_iff',
                                      'positive_example','negative_example'],
        })
    for name,expected in operator_inputs.items():
        require([p[2].split('.')[-1] for p in args[NS+name] if p[1]]==expected,
                'unexpected operator inputs for '+name)
    for name,needed in operator_proofs.items():
        require({NS+s for s in needed}<=edges[NS+name],'missing operator proof for '+name)
    for name,banned in {
        'Oblique':['FormAdjoint','Contractive','CarrierTrace','Projector','hs_read'],
        'Contractive':['FormAdjoint','Oblique','ProjectorsCommute','CarrierTrace','hs_read'],
        'HermitianEntries':['IndexAction','IndexPair','IndexPower'],
        'IndexPower':['HermitianEntries','IndexAction','TwoMinor','PairFold','WalkRoutes'],
        'TwoMinor':['IndexProduct','IndexPower','PairFold'],
    }.items():
        require(not {v.split('.')[-1] for v in by_name(name)} & set(banned),
                'comparison built into '+name)
    for stem in ('gram','projector','operator')+(() if native else ('deletion_operator',)):
        name=stem+'_from_datum'
        model=NS+stem+'_model'
        require(len(args[NS+name])==3 and not args[model] and NS+stem+'_laws' in edges[NS+name] and
                ALIAS+'hs_member_rule' in edges[NS+name] and ALIAS+'hs_response_exists' in edges[model] and
                NS+name in edges[model] and not by_name(name) & {ALIAS+'hs_response_exists','Nat',NS+'Critical'},
                'invalid Gram or projection recovery '+name)
    require(len(runs)==len(groups) and {x[0] for x in runs}==set(groups),'wrong replay groups')
    profiles=['profile\tdeclarations\ttheorems\tgenerated_recursors\troots']
    scopes={}
    for label,total,thms,recs in runs:
        scope=dependency_closure(edges,groups[label])
        require(total==len(scope) and thms==len(scope & args.keys()),'bad replay count '+label)
        if label=='modular':
            require((total,thms,recs)==(len(prior[0]),prior[4],prior[3]),'wrong modular replay')
            description=f"all {len(groups[label])} signed modular roots"
        else:
            description=' '.join(GROUPS[label])
        scopes[label]=scope
        profiles.append(f'{label}\t{total}\t{thms}\t{recs}\t'+description)
    profiles.append(f'union\t{len(edges)}\t{recordings}\t{recursors}\t'
                    f"{len(groups['modular'])} modular and {len(roots)} RH roots")
    index=['module\tline\tdeclaration\tkind\tproposition_binders\tdependencies_including_self\tprofiles']
    for n,(m,i,k) in roots.items():
        ps=[x[2].removeprefix(ALIAS) for x in args.get(n,[]) if x[1]]
        labels=','.join(x for x in scopes if n in scopes[x])
        index.append('\t'.join([m,str(i),n.removeprefix(NS),k,','.join(ps) or '-',
                               str(len(by_name(n.removeprefix(NS)))),labels or '-']))
    totals={'base':BASE, 'base_manifest':TREE, 'source_roots':len(roots),
            'native_roots':len(native_roots),'native_closure':len(independent),
            'new_theorems':len(roots.keys()&args.keys()),'new_definitions':len(roots.keys()-args.keys()),
            'modular_roots':len(groups['modular']),'inherited_declarations':len(modular),
            'inherited_theorems':len(modular & args.keys()),'rh_closure_declarations':len(extension),
            'additional_modular_declarations':len(supplemental),
            'additional_modular_theorems':len(supplemental & args.keys()),'replayed':len(rows),
            'height_declarations':len(height),'height_theorems':len(height & args.keys()),
            'new_generated':sorted(edges.keys()-original.keys()-roots.keys()-height),
            'recorded_theorems':recordings,'generated_recursors':recursors,
            'with_proposition_binders':sum(any(p[1] for p in a) for a in args.values())}
    coverage=['theorem\tsource\tproposition_binders\tprofiles\trecording']
    for name in sorted(args):
        origin=roots[name][0] if name in roots else 'historical height' if name in height else 'signed base'
        ps=[a[2].removeprefix(ALIAS) for a in args[name] if a[1]]
        labels=[x for x in scopes if name in scopes[x]]
        coverage.append('\t'.join([name.removeprefix(ALIAS),origin,','.join(ps) or '-',
                                   ','.join(labels) or 'union','hs_member_write']))
    stats,applied,projected=applications(book,args)
    totals.update(stats)
    return totals,{'applications.tsv':applied,'projections.tsv':projected,'profiles.tsv':'\n'.join(profiles)+'\n','inventory.tsv':'\n'.join(index)+'\n',
                   'recordings.tsv':'\n'.join(coverage)+'\n'}


def inspect_saved(base,raw=None,refresh=False,native=False):
    output=OUT/'native' if native else OUT
    target=output/'kernel.json.gz'
    if raw is None:
        raw=gzip.decompress(target.read_bytes())
    prior=json.loads(gzip.decompress((base.ROOT/'verification/kernel.json.gz').read_bytes()))
    totals,reports=analyze(json.loads(raw),prior,native)
    totals['ledger_sha256']=sha(raw)
    totals['files']={f:sha((ROOT/f).read_bytes()) for f in
                     ['verify.py','replay.py',*HEIGHT_FILES,'audit/BookCheck.lean.inc',*(m+'.lean' for m in (NATIVE if native else LOCAL))]}
    reports['totals.json']=json.dumps(totals,sort_keys=True,indent=2)+'\n'
    if refresh:
        output.mkdir(exist_ok=True,parents=True)
        target.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
        for name,body in reports.items():
            (output/name).write_text(body)
    require(gzip.decompress(target.read_bytes())==raw,'different replay')
    for name,body in reports.items():
        require((output/name).read_text()==body,'stale '+name)
    print('RH inventory verified,',totals['new_theorems'],'new theorems and',
          totals['replayed'],'declarations in the replay.')
