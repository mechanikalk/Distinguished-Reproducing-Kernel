"""Map three historical namespaces to draft counterparts, retaining every old status."""
from collections import Counter
import csv
import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / 'work-intrinsic-return-row-orbit/historical.tsv'
# The categories below compare mathematical content, never original Lean types.
CROSS = {
    'alternatingProduct.eq_1':'hp_minor hp_wedge',
    'crossPole.eq_1':'hp_wedge hp_correct',
    'crossPole_eq_zero_iff':'hp_zero',
    'crossPole_ne_zero_iff':'hp_zero hp_dependence',
    'corrected_riesz':'hp_wedge hp_evaluate hp_riesz',
    'corrected_riesz_conjugate':'hp_wedge hp_riesz_conjugate',
    'corrected_riesz_exists_unique':'hp_riesz_unique',
    'crossPole_add_left':'hp_pole_left hp_add_total',
    'crossPole_add_right':'hp_pole_right hp_add_total',
    'crossPole_smul':'hp_pole_scale hp_smul_total',
    'input_covariance':'hp_change_total hp_covariance hp_pole_unique',
    'mixed_lagrange':'hp_lagrange hp_mixed',
    'normSq_mixed_lagrange':'hp_modulus',
    'original_orientation_impossible':'hp_orientation',
    'original_riesz_false':'hp_standard hp_wrong_slot',
    'right_nondegenerate':'hp_separate',
    'scaledCrossPole.eq_1':'hp_smul hp_scaled_unique',
    'scaled_crossPole_ne_zero_iff':'hp_scaled_zero hp_zero hp_dependence',
    'scaled_mixed_lagrange':'hp_scaled_mixed',
    'scaled_riesz':'hp_scaled_riesz',
    'scaled_riesz_exists_unique':'hp_scaled_unique hp_riesz_unique',
    'scaled_self_lagrange':'hp_scaled_norm',
    'self_lagrange':'hp_norm hp_exterior',
    'volume_mulVec':'hp_det_total hp_det_unique hp_cofactor hp_volume_mulVec hp_volume_exact',
    'unitary_covariance':'hp_action_total hs_preserving_rigid hp_transport_read hp_unitary_covariance',
    'incident_left':'hp_incidence',
    'incident_right':'hp_incidence',
}
CYCLES = {
    'SignedAntiunitary.map_add':'hs_force_sum hs_cover hs_reversing_rigid hs_mirror_onto',
    'SignedAntiunitary.map_smul':'hs_force_scale hs_cover hs_reversing_rigid hs_mirror_onto',
    'SignedAntiunitary.pairing_map':'hs_reversal hs_form_star hs_mirror_law',
    'affine_pairing':'hs_affine',
    'antiunitary_crossRatio_domain':'hs_cross_domain hs_cross_star hs_cross_valid',
    'antiunitary_triangle_domain':'hs_omega_domain hs_omega_star hs_omega_valid',
    'antiunitary_triangle_iterate_domain':'hs_omega_orbit',
    'coordinateConjugation._proof_1':'hs_mirror_back hs_mirror_total hs_mirror_unique',
    'coordinateConjugation._proof_2':'hp_conjugate_add',
    'coordinateConjugation._proof_3':'hp_conjugate_scale',
    'coordinateConjugation._proof_4':'hp_conjugate_pair hs_mirror_law hs_form_star',
    'crossRatios_conjugated':'hs_cross_star hs_cross_valid',
    'normalized_triangle_rescaling':'hs_omega_scale',
    'projective_cancellation':'hs_cross_scale',
    'projective_cancellation_entries':'hs_entries',
    'signedDenominator.eq_1':'hs_affine',
    'signedHermitian.eq_1':'hs_pair hp_expansion',
    'signedHermitian_smul':'hs_first hs_second hs_lift_twice',
    'signedHermitian_swap':'hs_adjoint hs_swap',
    'triangleOrbitValue_cases':'hs_omega_orbit',
    'triangleOrbitValue_succ':'hs_omega_star hs_omega_orbit',
    'triangle_phase_orbit':'hs_omega_star hs_omega_orbit',
    'triangle_phase_orbit_range':'hs_omega_orbit',
    'triangle_phase_reversal':'hs_omega_star hs_omega_valid',
}
QUAD = {
    'diagonal_antiunitary':'hs_reversal hs_packet_iff',
    'pairDomain_antiunitary':'hs_reversed_domain',
    'pairEta_antiunitary':'hs_reversed_read',
    'pairProduct_antiunitary':'hs_reversed_product',
    'pair_product':'hs_paired_norm',
    'pairing_sub_left':'hs_minus_left',
    'pairing_sub_right':'hs_minus_right',
    'LineDomain.eq_1':'hp_domain_points',
    'exteriorPairing.eq_1':'hp_exterior',
    'gramDet2.eq_1':'hp_exterior hp_norm',
    'gramDet2_eq_det':'hp_exterior hp_lagrange_minor hp_norm',
    'polarLineSpread.eq_1':'hp_line_iff hs_projection',
    'polarLineSpread_formula':'hp_line_iff hp_line_laws',
    'polarLineSpread_volume_independent':'hp_line_iff hp_volume',
    'polarLineSpread_basis_change':'hp_change_total hp_covariance hp_line_basis',
    'pole_norm':'hp_norm',
    'pole_pair_domain':'hp_norm hp_line_domain hs_domain',
    'PairDomain.eq_1':'hs_domain',
    'diagonal_star':'hs_adjoint',
    'discarded.eq_1':'hs_drop',
    'discarded_eq':'hs_drop_value hs_drop_total',
    'discarded_norm':'hs_decompose',
    'mixed_projection_norm':'hs_decompose',
    'pairDomain_rescaling':'hs_projective hs_domain',
    'pairEta_projection':'hs_residual hs_projection',
    'pairEta_rescaling':'hs_projective',
    'pairing_smul_left':'hs_first',
    'pairing_smul_right':'hs_second',
    'pointLineSpread.eq_1':'hs_projection',
    'pointLineSpread_eq_pairEta':'hs_read hs_projection',
    'pointLineSpread_zero_iff':'hs_incident hs_projection',
    'projected.eq_1':'hs_drop hs_drop_value',
    'projected_norm':'hs_decompose',
    'projection_and_residual_norm':'hs_drop_total hs_residual_gram',
    'projection_exists_unique':'hs_drop_total hs_drop_unique',
    'projection_incident':'hs_drop_total',
    'projection_quadrance_identity':'hs_projection',
    'quadrance.eq_1':'hs_projection',
    'quadrance_add_spread':'hs_laws hs_projection',
    'quadrance_eq_one_sub_pairEta':'hs_laws',
    'quadrance_gram_formula':'hs_gram',
    'readouts_rescaling':'hs_projective',
    'retained_discarded_orthogonal':'hs_decompose',
}
PARTIAL = {
    'QuadranceSpread.linePairEta.eq_1':'hp_line',
    'QuadranceSpread.exterior_modulus_eq_pole_modulus':'hp_modulus hp_line_iff',
    'QuadranceSpread.pairPacket_antiunitary':'hs_packet_iff hs_packet_total',
    'QuadranceSpread.expression_antiunitary':'hs_expression',
    'QuadranceSpread.determinant_expression_antiunitary':'hs_det_value hs_det_reversal',
    'HermitianCycles.crossRatio.eq_1':'hs_cross hs_cross_domain',
    'HermitianCycles.crossRatio_affine':'hs_affine hs_cross',
    'HermitianCycles.omega.eq_1':'hs_omega hs_omega_domain',
    'HermitianCycles.omega_affine':'hs_affine hs_omega',
    'QuadranceSpread.readouts_star':'hs_laws',
}
def crosswalk(local):
    labels = {'CrossPole.'+k:v for k,v in CROSS.items()}
    labels.update({'HermitianCycles.'+k:v for k,v in CYCLES.items()})
    labels.update({'QuadranceSpread.'+k:v for k,v in QUAD.items()})
    with (HERE.parent/'logic/helpers.tsv').open() as f:
        helpers = {r['name']:r['test'] for r in csv.DictReader(f,delimiter='\t')}
    out = ['name\tprior_class\topen_comparison\tchecked_type_axioms\tdraft_scope\tdraft_names\ttest']
    c = Counter()
    count = Counter()
    with SOURCE.open('rb') as f:
        h = hashlib.sha256()
        for chunk in iter(lambda:f.read(65536),b''):
            h.update(chunk)
    if h.hexdigest() != '82ad953d8af1ec438ccee10acb6ef70135726da90e9c614d5bf94f5046f8b76f':
        raise ValueError('historical ledger changed')
    with SOURCE.open() as f:
        for r in csv.DictReader(f,delimiter='\t'):
            name = r['name']
            if not name.startswith(('Concise.CrossPole.', 'Concise.QuadranceSpread.', 'Concise.HermitianCycles.')):
                continue
            old = r['prior_class']
            short = name.removeprefix('Concise.')
            count[old] += 1
            if short in labels:
                status, roots = 'row analogue', labels.pop(short)
            elif short in PARTIAL:
                status, roots = 'partial', PARTIAL[short]
            elif old == 'open_filtered':
                status, roots = 'historical helper', ''
            elif old == 'arith_recovered':
                status, roots = 'earlier arithmetic', ''
            elif old == 'helper_replaced':
                status, roots = 'earlier replacement', ''
            else:
                status, roots = 'unmapped', ''
            if not set(roots.split()) <= set(local):
                raise ValueError(short)
            if (old=='open_filtered') != (name in helpers):
                raise ValueError('helper status '+name)
            c[status] += 1
            out.append('\t'.join([name,old,r['open_comparison'],r['checked_type_axioms'],status,
                                  roots,helpers.get(name,'')]))
    if labels or c['partial']!=len(PARTIAL) or count!=dict(open_types=111,open_filtered=37,
                                                           open_repaired=1,helper_replaced=5,arith_recovered=1):
        raise ValueError((labels,count,c))
    print('Three historical namespaces, unchanged statuses.',dict(c))
    return '\n'.join(out)+'\n'
