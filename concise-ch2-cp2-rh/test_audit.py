"""Regression checks against the saved kernel reports. This starts no Lean worker."""
import copy
import gzip
import json
import unittest

import verify

base=verify.foundation()
import replay


class AuditTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger=json.loads(gzip.decompress((replay.OUT/'kernel.json.gz').read_bytes()))
        cls.prior=json.loads(gzip.decompress((base.ROOT/'verification/kernel.json.gz').read_bytes()))
        cls.base_counts=json.loads((base.ROOT/'verification/totals.json').read_text())

    @staticmethod
    def find(rows,short):
        return next(row for row in rows if row[0]==replay.NS+short)

    def reject(self,change,message):
        ledger=copy.deepcopy(self.ledger)
        change(ledger)
        with self.assertRaisesRegex(ValueError,message):
            replay.analyze(ledger,self.prior)

    def test_weak_inputs(self):
        for name in ('mirror_bound','weak_label_iff','defect_bound','bound_examples','defect_bound_from_datum'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['hit',True,'other',[]]),
                            'unexpected weak comparison inputs for '+name)
        self.reject(lambda d:self.find(d[0],'WeakLabel')[3].append(replay.NS+'CompactLabel'),
                    'missing weak comparison')

    def test_weak_proofs(self):
        for name,target,message in [
                ('mirror_bound','cell_trace','missing weak comparison'),
                ('mirror_bound','label_unit','missing weak comparison'),
                ('weak_label_iff','mirror_bound','missing weak comparison'),
                ('defect_bound','label_laws','missing weak recovery'),
                ('defect_bound','weak_label_iff','missing weak recovery'),
                ('defect_bound_from_datum','bound_laws','missing weak recovery'),
                ('defect_bound_from_datum','bound_examples','missing weak recovery')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),message)

    def test_label_inputs(self):
        for name in ('label_unit','label_iff','label_laws','label_from_datum'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['reality',True,'other',[]]),
                            'unexpected compact label inputs for '+name)

    def test_label_proofs(self):
        for name,target,message in [
                ('label_unit',replay.ALIAS+'hs_cube_modulus','missing compact label comparison'),
                ('label_unit',replay.NS+'gram_unit','missing compact label comparison'),
                ('label_iff',replay.NS+'mirror_value','missing compact label comparison'),
                ('label_laws',replay.NS+'cycle_diamond','missing compact label recovery'),
                ('label_from_datum',replay.NS+'label_laws','missing compact label recovery')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(target),message)
        self.reject(lambda d:self.find(d[0],'CompactLabel')[3].append(replay.NS+'MirrorReading'),
                    'missing compact label comparison')

    def test_insertion_inputs(self):
        for name in ('cycle_diamond','insertion_from_datum'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['fixed',True,'other',[]]),
                            'unexpected insertion inputs for '+name)

    def test_insertion_proofs(self):
        for name,target in [('cycle_diamond','ray_diamond'),('cycle_diamond','insertion_iff'),
                            ('insertion_from_datum','cycle_diamond'),('insertion_from_datum','cycle_laws'),
                            ('insertion_model','insertion_from_datum')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing cycle diamond proof')

    def test_ray_inputs(self):
        for name in ('coefficient_shift','coefficient_ray','ray_diamond','ray_from_datum'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['fixed',True,'other',[]]),
                            'unexpected coefficient ray inputs for '+name)

    def test_ray_proofs(self):
        for name,target,message in [
                ('coefficient_shift','coefficient_reality','missing coefficient ray calculation'),
                ('coefficient_ray','mirror_exact','missing coefficient ray calculation'),
                ('coefficient_ray','mirror_value','missing coefficient ray calculation'),
                ('ray_diamond','two_five_laws','missing mirror diamond proof'),
                ('ray_diamond','coefficient_ray','missing mirror diamond proof'),
                ('ray_from_datum','ray_diamond','missing mirror diamond proof')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),message)
        self.reject(lambda d:self.find(d[0],'CoefficientShift')[3].append(replay.NS+'MirrorReading'),
                    'missing coefficient ray calculation')

    def test_two_orders_at_ten(self):
        for name,target,message in [
                ('signed_ten','norm_difference','missing signed norm product'),
                ('signed_ten','norm_square_sum','missing signed norm product'),
                ('signed_ten','norm_products','missing signed norm product'),
                ('signed_ten','twice_scale','missing signed norm product'),
                ('two_pencils','signed_ten','missing signed norm product'),
                ('norm_hit','hit_iff','missing signed norm product'),
                ('hit_iff','pencil_chart','missing two composite readings'),
                ('column_products','polar_row_iff','missing two composite readings'),
                ('composite_matches','product_test','missing two composite readings'),
                ('two_pencils','composite_matches','missing two composite readings'),
                ('ten_pencils','two_pencils','missing two-prime pencil return'),
                ('ten_pencils','prime_bisector','missing two-prime pencil return'),
                ('ten_from_datum','pencil_laws','missing two-prime pencil return')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),message)

    def test_no_assumed_pencil_hits(self):
        for name in ('hit_iff','norm_hit','signed_ten','composite_matches','two_pencils','ten_pencils','ten_from_datum'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['hit',True,'other',[]]),
                            'unexpected composite pencil inputs for '+name)
        self.reject(lambda d:self.find(d[0],'PencilHit')[3].append(replay.ALIAS+'am_star'),
                    'missing two composite readings')

    def test_two_defects_use_the_geometry_and_the_composite(self):
        for name,target,message in [
                ('incidence_product','root_frame','missing two-defect product'),
                ('energy_bisector','bisector_gap','missing signed energy difference'),
                ('energy_bisector','defect_order','missing signed energy difference'),
                ('real_gap','exchanged_minor','missing two-defect product'),
                ('real_gap_product','real_quadrance','missing two-defect product'),
                ('real_gap_product','gap_square','missing two-defect product'),
                ('column_alternatives','compact_column_iff','missing exchange or bisector'),
                ('split_comparison','bisector_iff','missing exchange or bisector'),
                ('prime_bisector','common_contact_iff','missing joint two-prime return'),
                ('prime_bisector','deletion_conjugate','missing joint two-prime return'),
                ('bisector_test_from_datum','prime_bisector','missing joint two-prime return')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),message)

    def test_two_defects_do_not_assume_the_comparison(self):
        for name in ('root_exchange_iff','split_comparison','prime_bisector','bisector_test_from_datum',
                     'energy_bisector','incidence_product'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['assumed',True,'other',[]]),
                            'unexpected two-defect inputs for '+name)

    def test_density_unconditional_inputs(self):
        for name in ('compact_match','marker_density','density_label_iff','density_laws','density_from_datum'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['match',True,'other',[]]),
                            'unexpected chart inputs for '+name)
        self.reject(lambda d:self.find(d[0],'DensityLabel')[3].append(replay.NS+'CompactLabel'),
                    'answer built into density test')

    def test_density_uses_actual_response_and_both_faces(self):
        for name,target in [('compact_match','response_det'),('compact_match','metric_inverse_area'),
                            ('marker_density','partner_density'),('marker_density','compact_match'),
                            ('marker_density','marker_orbit'),('density_label_iff','compact_match'),
                            ('density_laws','label_laws'),('density_laws','bound_examples')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing chart proof for '+name)

    def test_two_five_projection_premises(self):
        for name in ('short_mirror','compact_commute','mirror_projection_test','defect_pair_point',
                     'pair_compact_iff','defect_projector_laws','defect_projector_from_datum','defect_projector_model'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['commutes',True,'other',[]]),
                            'unexpected motion inputs for '+name)

    def test_two_five_projection_dependencies(self):
        for name,target in [('compact_commute','orthogonal_commute'),('compact_commute','bracket_spread'),
                            ('mirror_projection_test','projector_pair_trace'),('mirror_projection_test','label_unit'),
                            ('pair_compact_iff','mirror_value'),('defect_projector_laws','defect_pair_point'),
                            ('defect_projector_laws','label_laws'),('defect_projector_laws','short_mirror'),
                            ('defect_projector_laws','mirror_projection_test'),
                            ('defect_projector_from_datum','defect_projector_laws')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing motion proof for '+name)

    def test_positive_return_inputs(self):
        for name in ('interval_roots','interval_coefficient','interval_laws','product_self_iff',
                     'product_adjoint_read','self_comparison','quarter_closed','quarter_action',
                     'quarter_laws','quarter_trace_laws','positive_return','positive_return_from_datum',
                     'positive_return_model'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['self_adjoint',True,'other',[]]),
                            'unexpected operator inputs for '+name)

    def test_positive_return_proofs(self):
        for name,target in [('interval_laws','interval_roots'),('interval_laws','interval_joint_excess'),
                            ('quarter_laws','quarter_closed'),('quarter_laws','quarter_action'),
                            ('quarter_trace_laws','quarter_shift'),('product_adjoint_read','product_self_iff'),
                            ('self_comparison','product_adjoint_laws'),('positive_return','trace_energy'),
                            ('positive_return','trace_line'),('positive_return','self_comparison')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing operator proof for '+name)

    def test_deletion_operator_inputs(self):
        for name in ('negative_split','positive_example','negative_example','oblique_unit_iff',
                     'deletion_operator_laws','deletion_operator_from_datum','deletion_operator_model'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['contractive',True,'other',[]]),
                            'unexpected operator inputs for '+name)

    def test_deletion_operator_proofs(self):
        for name,target in [('negative_split','deleted_live'),('negative_example','negative_split'),
                            ('positive_example','oblique_unit_iff'),('oblique_unit_iff','compact_commute'),
                            ('deletion_operator_laws','negative_example'),('deletion_operator_laws','operator_laws')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing operator proof for '+name)

    def test_reciprocal_projection_inputs(self):
        for name in ('reciprocal_axis','reciprocal_polar','reciprocal_pair','reciprocal_projectors',
                     'reciprocal_deletion','reciprocal_laws','reciprocal_from_datum','reciprocal_model'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['commutes',True,'other',[]]),
                            'unexpected motion inputs for '+name)

    def test_reciprocal_projection_construction(self):
        for name,target in [('reciprocal_pair','three_positive'),('reciprocal_pair','reciprocal_polar'),
                            ('reciprocal_projectors','reciprocal_axis'),('reciprocal_projectors','reciprocal_pair'),
                            ('reciprocal_projectors','compact_commute'),('reciprocal_projectors','projector_pair_trace'),
                            ('reciprocal_deletion','deletion_data'),('reciprocal_deletion','deletion_joint'),
                            ('reciprocal_laws','two_five'),('reciprocal_laws','reciprocal_projectors'),
                            ('reciprocal_laws','reciprocal_deletion'),('reciprocal_from_datum','reciprocal_laws')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing motion proof for '+name)

    def test_marker_motion_premises(self):
        for name in ('marker_motions','marker_factor_unique','factor_order','marker_transport',
                     'marker_factor_laws','marker_factor_from_datum','marker_factor_model'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['comparison',True,'other',[]]),
                            'unexpected motion inputs for '+name)

    def test_marker_motion_dependencies(self):
        for name,target in [('marker_motions','signed_orbit'),('marker_factor_unique','marker_denominator'),
                            ('factor_difference','marker_shift'),('factor_order','lift_diagonal'),
                            ('marker_transport','factor_order'),('marker_transport','common_factor'),
                            ('marker_transport','marker_density'),('marker_factor_laws','marker_motions'),
                            ('marker_factor_from_datum','marker_factor_laws')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing motion proof for '+name)

    def test_no_transverse_order_assumption(self):
        for name in ('axis_marker','transverse_ricci','transverse_gap','transverse_order',
                     'transverse_laws','transverse_from_datum','transverse_model'):
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['comparison',True,'other',[]]),
                            'unexpected chart inputs for '+name)

    def test_transverse_readings_and_order(self):
        for name,target in [('transverse_metric','trace_basis'),('transverse_ricci','ricci_factor'),
                            ('transverse_gap','signed_product_cancel'),('transverse_order','defect_order'),
                            ('transverse_order','transverse_gap'),('transverse_laws','marker_reading'),
                            ('transverse_laws','axis_marker'),('transverse_laws','marker_density')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda d:self.find(d[0],name)[3].remove(replay.NS+target),
                            'missing chart proof for '+name)

    def test_density_matches_exactly_real_coordinates(self):
        # Small Gaussian integers, with all components and products exact.
        pts=[complex(x,y) for x in range(-3,4) for y in range(-3,4)]
        counts=[0,0,0]
        for u in pts:
            for v in pts:
                diag=1+u*u.conjugate()+v*v.conjugate()
                mixed=1+u*u+v*v
                match=mixed!=0 and diag**3==mixed**3
                self.assertEqual(match,u.imag==0 and v.imag==0)
                counts[0 if mixed==0 else 1 if match else 2]+=1
        self.assertTrue(all(counts))

    def test_marker_proof_uses_both_faces_and_minima(self):
        for name,target in [('energy_marker','defect_half'),('split_markers','energy_marker'),
                            ('marker_orbit','raw_scale'),('marker_orbit','shell_orbit'),
                            ('marker_laws','prime_minima'),('markers_from_datum','marker_laws')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda data:self.find(data[0],name)[3].remove(replay.NS+target),
                            'missing marker proof for '+name)

    def test_markers_do_not_assume_a_comparison(self):
        for name in ['marker_orbit','marker_laws','energy_marker','split_markers']:
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['assumed',True,'other',[]]),
                            'unexpected marker premises for '+name)

    def test_minima_use_both_primes_and_geometry(self):
        for name,target,message in [
                ('minima_from_datum','turn_exists','missing prime minimum'),
                ('prime_minima','two_five','missing prime minimum'),
                ('prime_minima','defect_order','missing prime minimum'),
                ('defect_minimum','polar_minimum','missing defect projection'),
                ('projected_energy','split_energy','missing defect projection'),
                ('defect_order','defect_half','missing defect projection')]:
            with self.subTest(name=name,target=target):
                self.reject(lambda data:self.find(data[0],name)[3].remove(replay.NS+target),message)

    def test_minima_admit_no_order_premise(self):
        for name in ['defect_order','prime_minima','defect_minimum','projected_energy']:
            def add_input(data):
                args=self.find(data[1],name)[1]
                args.append(args[-1])
            with self.subTest(name=name):
                self.reject(add_input,'unexpected projection inputs for '+name)

    def test_census(self):
        counts,_=replay.analyze(self.ledger,self.prior)
        roots=replay.locations()
        theorems=sum(k=='theorem' for _,_,k in roots.values())
        height=verify.height_data()
        self.assertEqual(len(height),496)
        self.assertTrue(height.isdisjoint(roots))
        self.assertTrue(height.isdisjoint(n for n,*_ in self.prior[0]))
        self.assertEqual(counts['height_declarations'],len(height))
        historical=sum(n in height for n,*_ in self.ledger[1])
        self.assertEqual(counts['height_theorems'],historical)
        self.assertEqual(counts['new_theorems'],theorems)
        self.assertEqual(counts['new_definitions'],len(roots)-theorems)
        self.assertEqual(counts['modular_roots'],self.base_counts['roots'])
        self.assertEqual(counts['inherited_declarations'],self.base_counts['declarations'])
        self.assertEqual(counts['inherited_theorems'],self.base_counts['recorded_theorems'])
        self.assertEqual(counts['recorded_theorems'],
                         self.base_counts['recorded_theorems']+historical+theorems)
        self.assertEqual(counts['joint_statements'],counts['recorded_theorems'])
        self.assertEqual(counts['replayed'],self.base_counts['declarations']+
                         len(height)+len(roots)+len(counts['new_generated']))
        self.assertEqual(counts['replayed'],counts['rh_closure_declarations']+counts['additional_modular_declarations'])

    def test_signed_theorem_removed_with_its_record(self):
        def omit(d):
            name=replay.ALIAS+'hs_fold_exists'
            for rows in d[:2]:
                rows.remove(next(row for row in rows if row[0]==name))
            d[4]-=1
        self.reject(omit,'missing signed declaration')

    def test_changed_signed_binder(self):
        def alter(d):
            row=next(row for row in d[1] if row[0]==replay.ALIAS+'hs_member_write')
            row[1][0][1]=not row[1][0][1]
        self.reject(alter,'changed signed theorem analysis')

    def test_changed_signed_result_dependencies(self):
        def alter(d):
            row=next(row for row in d[1] if row[0]==replay.ALIAS+'hs_fold_iff')
            row[2].append(replay.NS+'SpectralLaws')
        self.reject(alter,'changed signed theorem analysis')

    def test_modular_profile(self):
        def alter(d):
            profile=next(row for row in d[2] if row[0]=='modular')
            profile[3]+=1
        self.reject(alter,'wrong modular replay')

    def test_existence_premise(self):
        self.reject(lambda d:self.find(d[1],'model')[1].append(['a',True,'other',[]]),
                    'model has a premise')

    def test_new_datum_premise(self):
        self.reject(lambda d:self.find(d[1],'from_datum')[1].append(['a',True,'other',[]]),
                    'unexpected datum requirement')

    def test_general_result_uses_example(self):
        self.reject(lambda d:self.find(d[0],'from_datum')[3].append(replay.NS+'model'),
                    'universal result depends on example')

    def test_stored_solution(self):
        self.reject(lambda d:self.find(d[0],'SpectralLaws')[3].append(replay.ALIAS+'rax_solution'),
                    'assumed the original solution')

    def test_line_hidden_in_endpoint(self):
        self.reject(lambda d:self.find(d[0],'Boundary')[3].append(replay.NS+'Critical'),
                    'spectral condition hidden in boundary')

    def test_line_used_in_example(self):
        self.reject(lambda d:self.find(d[0],'first_boundary')[3].append(replay.NS+'Critical'),
                    'witness depends on line test')

    def test_boundary_uses_example(self):
        self.reject(lambda d:self.find(d[0],'boundary_line')[3].append(replay.NS+'first_step'),
                    'general boundary uses example')

    def test_restricted_fibre(self):
        self.reject(lambda d:self.find(d[0],'casimir_fibre')[3].append(replay.NS+'Boundary'),
                    'spectral restriction on Weyl fibre')

    def test_node_uses_casimir(self):
        self.reject(lambda d:self.find(d[0],'node_laws')[3].append(replay.NS+'Casimir'),
                    'arithmetic uses a spectral declaration')

    def test_extra_conditions(self):
        for name in ['boundary_line','first_boundary','boundary_swap','exponent_pair',
                     'node_laws','forward_fixed']:
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[1],name)[1].append(['h',True,'other',[]]),
                            'unexpected premises for '+name)

    def test_old_spectral_branch_used_by_arithmetic(self):
        self.reject(lambda d:self.find(d[0],'native_laws')[3].append(replay.NS+'Critical'),
                    'arithmetic uses a spectral declaration')

    def test_no_grade_or_finiteness_in_transfer(self):
        for extra in ('Grade','Depth','LevelLaws','FiniteImages','PrimeEquation'):
            with self.subTest(extra=extra):
                self.reject(lambda d:self.find(d[0],'TransferLaws')[3].append(replay.NS+extra),
                            'grade or finiteness in transfer statement')

    def test_transfer_is_from_datum(self):
        self.reject(lambda d:self.find(d[1],'transfer_from_datum')[1].append(
            ['h',True,replay.NS+'LevelLaws',[]]),'unexpected shift input')

    def test_transfer_no_supplied_level_laws(self):
        self.reject(lambda d:self.find(d[1],'transfer_laws')[1].append(
            ['h',True,replay.NS+'LevelLaws',[]]),'unexpected premises for transfer_laws')

    def test_transfer_independent_of_generic_shift(self):
        self.reject(lambda d:self.find(d[0],'transfer_from_datum')[3].append(replay.NS+'forward_fixed'),
                    'external transfer supplier')

    def test_transfer_cannot_skip_exact_rows(self):
        self.reject(lambda d:self.find(d[0],'exact_shift_iff')[3].remove(replay.NS+'exact_incoming'),
                    'incomplete transfer proof')

    def test_spectral_record_uses_scalar_readings(self):
        for name in ['adjoint_pairing','reading_laws']:
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[0],'spectral_laws')[3].remove(replay.NS+name),
                            'missing spectral proof')

    def test_prime_paths_reach_the_spectral_record(self):
        self.reject(lambda d:self.find(d[0],'spectral_laws')[3].remove(replay.NS+'packet_laws'),
                    'incomplete prime paths')

    def test_packet_line_needs_energy_and_cell_multipliers(self):
        # Break the route from packet_line to one supplier at a time.
        # The supplier itself stays in the inventory and remains recorded.
        for name in ('packet_energy','cell_multipliers'):
            def disconnect(d):
                edges={r[0]:set(r[3]) for r in d[0]}
                target=replay.NS+name
                scope=replay.dependency_closure(edges,[replay.NS+'packet_line'])
                self.assertIn(target,scope)
                for n,_,_,refs,_ in d[0]:
                    if n in scope and target in refs:
                        refs.remove(target)
            with self.subTest(name=name):
                self.reject(disconnect,'missing prime energy calculation')

    def test_packet_line_independent_of_radial_boundary(self):
        self.reject(lambda d:self.find(d[0],'packet_line')[3].append(replay.NS+'boundary_line'),
                    'missing prime energy calculation')

    def test_packet_root_has_no_hidden_prime_or_line_test(self):
        # The independent determinant recursion checks CellStep before the boundary check.
        self.reject(lambda d:self.find(d[0],'CellStep')[3].append(replay.NS+'PrimeEquation'),
                    'incomplete continuant reduction')
        for extra in ('PrimeEquation','Critical'):
            with self.subTest(extra=extra):
                self.reject(lambda d:self.find(d[0],'PacketRoot')[3].append(replay.NS+extra),
                            'extra condition in packet root')

    def test_first_packet_does_not_assume_line_test(self):
        self.reject(lambda d:self.find(d[0],'first_packet')[3].append(replay.NS+'packet_line'),
                    'prime example depends on line test')

    def test_order_test_uses_actual_primes_and_steps(self):
        for source,target in [('path_dependence','distinct_primes'),('ordered_path','two_formula'),
                              ('scaled_advance','packet_scale'),('spectral_laws','path_dependence')]:
            with self.subTest(source=source,target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),
                            'missing path order test')

    def test_path_order_does_not_use_line_membership(self):
        self.reject(lambda d:self.find(d[0],'path_dependence')[3].append(replay.NS+'packet_line'),
                    'missing path order test')

    def test_path_to_continuant(self):
        for source,target in [('packet_continuant','continuant_step'),('packet_continuant','prime_returns'),
                              ('packet_continuant','packet_normalize')]:
            with self.subTest(source=source,target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),
                            'incomplete continuant reduction')

    def test_cube_requires_all_orders_and_the_flip(self):
        for source,target in [('cube_readings','cube_orders'),('all_traces','triple_flip'),
                              ('all_traces','triple_rotate'),('cube_reading','triple_offset'),
                              ('cube_reading','cube_formula')]:
            with self.subTest(source=source,target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),
                            'incomplete cube calculation')

    def test_composites_have_no_line_premise(self):
        self.reject(lambda d:self.find(d[0],'composite_laws')[3].append(replay.NS+'Critical'),
                    'composites must be independent')

    def test_composite_record_and_recovery(self):
        for source,target in [('spectral_laws','composite_laws'),('composite_laws','trace_recover'),
                              ('composite_laws','diamond_gap'),('composite_laws','euler_laws')]:
            with self.subTest(source=source,target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),
                            'missing composite result')

    def test_trace_and_core_applied(self):
        for proof in ['trace_laws','core_laws']:
            with self.subTest(proof=proof):
                self.reject(lambda d:self.find(d[0],'spectral_laws')[3].remove(replay.NS+proof),
                            'missing trace or core result')
                self.reject(lambda d:self.find(d[1],proof)[1].append(['a',True,'other',[]]),
                            'unexpected path premise')
                def remove(d):
                    d[5][2]=[a for a in d[5][2] if a[0]!=replay.NS+proof]
                self.reject(remove,'incomplete application '+proof)

    def test_trace_needs_both_columns_and_actual_orders(self):
        for source,target,msg in [('trace_laws','cube_diagonal','incomplete two-column'),
                                  ('trace_laws','packet_columns','incomplete two-column'),
                                  ('trace_laws','packet_disagrees','incomplete two-column'),
                                  ('trace_order_gap','four_swap','missing order comparison'),
                                  ('trace_witness','distinct_primes','missing order comparison')]:
            with self.subTest(source=source,target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),msg)

    def test_local_paths_are_independent_of_line(self):
        self.reject(lambda d:self.find(d[0],'local_laws')[3].append(replay.NS+'Critical'),
                    'circular local comparison')
        self.reject(lambda d:self.find(d[0],'local_value')[3].remove(replay.NS+'continuant_step'),
                    'incomplete local comparison')
        self.reject(lambda d:self.find(d[0],'adjoint_gap')[3].remove(replay.NS+'mixed_gap'),
                    'incomplete local comparison')

    def test_normalized_action_requires_both_directions(self):
        for target in ['scaled_four','scaled_converse','positive_scale']:
            with self.subTest(target=target):
                self.reject(lambda d:self.find(d[0],'column_turn')[3].remove(replay.NS+target),
                            'incomplete normalized square')

    def test_recovered_all_applications(self):
        book=self.ledger[5]
        paths,uses=book[5]
        self.assertEqual(len(paths),self.ledger[4])
        self.assertEqual(set(uses),set(dict(book[2])))
        for proof in ('contact_laws','trace_laws','frame_chart','frame_walk'):
            self.assertIn(replay.NS+proof,uses)
        self.reject(lambda d:d[5][5][1].remove(replay.NS+'contact_laws'),
                    'mismatched projected proof inputs')

    def test_frame_supplies_walk_for_local_paths(self):
        args={n:bs for n,bs,_ in self.ledger[1]}
        inst=dict(self.ledger[5][2])
        for short in ['local_laws','local_witness','first_packet','first_trace']:
            n=replay.NS+short
            fixed,_,mapping=inst[n]
            self.assertEqual(fixed,list(range(len(args[n]))))
            self.assertIn(len(self.ledger[5][3])-3,mapping)
            self.assertIn(len(self.ledger[5][3])-2,mapping)

    def test_deletion_keeps_unit_norm_out_of_graph(self):
        self.reject(lambda d:self.find(d[0],'DeletionAction')[3].append(replay.NS+'NormAt'),
                    'circular deletion argument')

    def test_deletion_derives_center_and_skew_test(self):
        for source,target in [('deletion_laws','deletion_extension'),
                              ('deletion_laws','transpose_skew'),
                              ('deletion_joint','paired_coefficient')]:
            with self.subTest(target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),
                            'incomplete deletion argument')

    def test_paired_distance_uses_internal_geometry(self):
        for source,targets in [('deletion_laws',('split_energy',)),
                               ('DeletionLaws',('SplitEnergy',)),
                               ('split_energy',('root_discriminant','plane_gap','plane_distance'))]:
            edges = set(self.find(self.ledger[0],source)[3])
            for target in targets:
                self.assertIn(replay.NS+target,edges)
        args = self.find(self.ledger[1],'split_energy')[1]
        self.assertEqual([h.split('.')[-1] for _,prop,h,_ in args if prop],
                         ['rw_marked','am_star','Aligned','am_mul','IntrinsicSum'])

    def test_deletion_no_analytic_input(self):
        self.reject(lambda d:self.find(d[1],'deletion_laws')[1].append(['zeta',True,'other',[]]),
                    'unexpected deletion premise')

    def test_actual_cube_removes_the_residual_branch(self):
        self.reject(lambda d:self.find(d[0],'reciprocal_cubic')[3].remove(replay.ALIAS+'hs_real_cube'),
                    'missing joint reading proof')

    def test_three_readings_uses_both_deletions_and_both_routes(self):
        for key in ['deletion_square','recover_removed','deleted_product','read_examples']:
            with self.subTest(key=key):
                self.reject(lambda d:self.find(d[0],'read_laws')[3].remove(replay.NS+key),
                            'missing joint reading proof')

    def test_reading_does_not_assume_return(self):
        self.reject(lambda d:self.find(d[0],'ReciprocalRead')[3].append(replay.ALIAS+'hs_central'),
                    'circular joint reading proof')

    def test_intersection_does_not_assume_reading(self):
        self.reject(lambda d:self.find(d[0],'DeletionSquare')[3].append(replay.NS+'ReciprocalRead'),
                    'circular joint reading proof')

    def test_joint_read_no_added_premise(self):
        for key in ('read_laws','read_diamond'):
            with self.subTest(key=key):
                self.reject(lambda d:self.find(d[1],key)[1].append(['common',True,'other',[]]),
                            'unexpected joint reading premise')

    def test_contact_matchers_have_only_their_declared_owner(self):
        for i in (1,2):
            with self.subTest(i=i):
                self.reject(lambda d:self.find(d[0],'contact_laws')[3].append(
                    replay.NS+'contact_tables.match_'+str(i)),'incorrect generated matcher')

    def test_contact_requires_the_incidence_proof(self):
        for name,target in [('contact_force',replay.ALIAS+'sgl_project'),
                            ('common_contact_iff',replay.NS+'contact_path'),
                            ('contact_laws',replay.NS+'common_contact_iff'),
                            ('reflection_laws',replay.NS+'reflected_product'),
                            ('reflection_examples',replay.NS+'realize_deletion')]:
            with self.subTest(name=name):
                self.reject(lambda d:self.find(d[0],name)[3].remove(target),
                            'missing contact proof')

    def test_contact_adds_no_coefficient_assumption(self):
        for key in ('contact_laws','reflection_laws'):
            with self.subTest(key=key):
                self.reject(lambda d:self.find(d[1],key)[1].append(['fixed',True,'other',[]]),
                            'unexpected contact premise')

    def test_contact_uses_only_raw_comparisons(self):
        for key,target in [('Survives',replay.ALIAS+'hs_central'),
                           ('CommonContact',replay.NS+'NormAt'),
                           ('Reflects',replay.NS+'ReciprocalRead')]:
            with self.subTest(key=key):
                self.reject(lambda d:self.find(d[0],key)[3].append(target),
                            'circular contact proof')

    def test_two_five_uses_the_actual_primes(self):
        self.reject(lambda d:self.find(d[0],'two_five')[3].remove(replay.NS+'prime_five'),
                    'incomplete two-prime test')

    def test_two_five_does_not_assume_the_line(self):
        # The diamond reaches TwoFiveLaws, so its dependency check runs first.
        self.reject(lambda d:self.find(d[0],'TwoFiveLaws')[3].append(replay.NS+'Critical'),
                    'missing mirror diamond proof')
        # Casimir itself is excluded separately by the two-prime check.
        self.reject(lambda d:self.find(d[0],'TwoFiveLaws')[3].append(replay.NS+'Casimir'),
                    'circular two-prime test')

    def test_approximation_cannot_assume_criticality(self):
        self.reject(lambda d:self.find(d[0],'TraceApproach')[3].append(replay.NS+'Critical'),
                    'circular or incomplete trace approximation')

    def test_approximation_uses_distance_bound(self):
        self.reject(lambda d:self.find(d[0],'trace_closed')[3].remove(replay.NS+'line_bound'),
                    'missing trace limit proof')

    def test_trace_cannot_assume_criticality(self):
        self.reject(lambda d:self.find(d[0],'TraceAgreement')[3].append(replay.NS+'Critical'),
                    'circular trace comparison')

    def test_two_pass_energy_is_required(self):
        for source,target in [('trace_balance','double_column'),('repeat_energy','combine_step'),
                              ('trace_balance','second_energy'),('trace_energy','energy_close')]:
            with self.subTest(source=source,target=target):
                self.reject(lambda d:self.find(d[0],source)[3].remove(replay.NS+target),
                            'incomplete loop energy')

    def test_trace_zero_cannot_assume_the_line(self):
        self.reject(lambda d:self.find(d[0],'trace_energy')[3].append(replay.NS+'Critical'),
                    'circular loop test')
        self.reject(lambda d:self.find(d[0],'trace_laws')[3].remove(replay.NS+'first_trace'),
                    'missing loop root result')

    def test_core_needs_arithmetic_and_both_cell_directions(self):
        for source,target in [('norm_path_strip','prime_divides_product'),
                              ('core_path_unique','channel_swap'),('core_reading_iff','cell_path_norm'),
                              ('core_reading_iff','norm_path_cells')]:
            with self.subTest(source=source,target=target):
                def disconnect(d):
                    self.find(d[0],source)[3].remove(replay.NS+target)
                    # The reverse construction also uses the forward conversion
                    # on every prefix to recover a nonzero Gaussian mark.
                    if target=='cell_path_norm':
                        self.find(d[0],'norm_path_cells')[3].remove(replay.NS+target)
                self.reject(disconnect,'incomplete core descent')

    def test_core_has_no_assumed_order_agreement(self):
        self.reject(lambda d:self.find(d[0],'core_laws')[3].append(replay.NS+'TraceAgreement'),
                    'additional core input')
        self.reject(lambda d:self.find(d[0],'core_laws')[3].remove(replay.NS+'core_divisor'),
                    'missing core recurrence')

    def test_shared_native_proofs(self):
        native=json.loads(gzip.decompress((replay.OUT/'native/kernel.json.gz').read_bytes()))
        replay.analyze(native,self.prior,native=True)
        for i in (0,1):
            combined={r[0]:r for r in self.ledger[i]}
            for row in native[i]:
                self.assertEqual(combined[row[0]],row,row[0])

        combined=dict(self.ledger[5][2])
        for n,inst in native[5][2]:
            self.assertEqual(combined[n],inst,n)

    def test_spectral_laws_are_applied(self):
        def remove(d):
            d[5][2]=[a for a in d[5][2] if a[0]!=replay.NS+'spectral_laws']
        self.reject(remove,'incomplete application spectral_laws')

    def test_reject_duplicate_specialization(self):
        self.reject(lambda d:d[5][2].append(d[5][2][0]),'wrong joint inventory')

    def test_missing_recording(self):
        self.reject(lambda d:d[1].pop(),'incomplete recording')

    def test_changed_base(self):
        def alter(d):
            row=next(r for r in d[0] if r[0]==replay.ALIAS+'am_mul')
            row[2]='altered'
        self.reject(alter,'changed dependency')

    def test_axiom(self):
        self.reject(lambda d:self.find(d[0],'ratio').__setitem__(1,'axiom'),
                    'uncertified declaration kind')

    def test_profile_subset(self):
        self.reject(lambda d:d[2].pop(),'wrong replay groups')


if __name__=='__main__':
    unittest.main()
