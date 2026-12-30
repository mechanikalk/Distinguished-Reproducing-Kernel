"""Checks for the independent arithmetic branch. No spectral sources or Lean jobs."""
import copy
import gzip
import json
import unittest
from fractions import Fraction
from itertools import combinations_with_replacement, product

import verify

base=verify.foundation()
import replay


class NativeAuditTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger=json.loads(gzip.decompress((replay.OUT/'native/kernel.json.gz').read_bytes()))
        cls.prior=json.loads(gzip.decompress((base.ROOT/'verification/kernel.json.gz').read_bytes()))

    def reject(self,part,name,change,message):
        ledger=copy.deepcopy(self.ledger)
        row=next(r for r in ledger[part] if r[0]==replay.NS+name)
        change(row)
        with self.assertRaisesRegex(ValueError,message):
            replay.analyze(ledger,self.prior,native=True)

    def test_band_selection_inputs(self):
        for name in ('band_from_datum','band_laws','band_model','rank_read_lock','weight_descent','sixth_pair'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['phase',True,'other',[]]),
                            'unexpected operator inputs for '+name)

    def test_band_selection_proofs(self):
        for name,target in [('band_laws','sixth_distinct'),('band_laws','rank_read_lock'),
                            ('band_parity','weight_descent'),('weight_descent','sixth_pair')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),
                            'missing operator proof for '+name)

    def test_operator_inputs(self):
        for name in ('operator_from_datum','operator_model','oblique_reading','oblique_criterion',
                     'index_laws','hermitian_eigen','index_power_hermitian','index_normalized_trace',
                     'index_newton_total'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['extra',True,'other',[]]),
                            'unexpected operator inputs for '+name)

    def test_operator_proofs(self):
        for name,target in [('oblique_reading','oblique_adjoint'),('oblique_criterion','oblique_one_test'),
                            ('oblique_norm_trace','dyad_pair_trace'),('index_laws','index_power_real'),
                            ('matrix_right','index_exchange'),('hermitian_eigen','hermitian_action'),
                            ('index_walk_trace','index_walk_weight'),('index_newton','minor_twice')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),
                            'missing operator proof for '+name)

    def test_complete(self):
        totals,reports=replay.analyze(self.ledger,self.prior,native=True)
        roots=replay.locations(native=True)
        height=verify.height_data()
        historical={n for n,k,*_ in self.ledger[0] if n in height and k=='theorem'}
        local=sum(k=='theorem' for _,_,k in roots.values())
        self.assertEqual(totals['inherited_declarations'],len(self.prior[0]))
        self.assertEqual(totals['inherited_theorems'],self.prior[4])
        self.assertEqual(totals['height_declarations'],len(height))
        self.assertEqual(totals['height_theorems'],len(historical))
        self.assertTrue(replay.HEIGHT_ROOTS<=historical)
        self.assertEqual(totals['new_generated'],[replay.NS+n+'.match_1' for n in
                         ('chart_moving_loss','origin_test','rank_embed')])
        self.assertEqual(totals['source_roots'],totals['native_roots'])
        self.assertEqual(totals['replayed'],len(self.prior[0])+len(height)+len(roots)+3)
        self.assertEqual(totals['recorded_theorems'],self.prior[4]+len(historical)+local)
        rows=reports['recordings.tsv'].splitlines()[1:]
        self.assertEqual(len(rows),totals['recorded_theorems'])
        self.assertEqual({line.split('\t')[0] for line in rows if line.split('\t')[1]=='historical height'},
                         {n.removeprefix(replay.ALIAS) for n in historical})

    def test_compact_application_counts_match_notes(self):
        notes=(replay.ROOT/'NATIVE.md').read_text()
        totals=json.loads((replay.OUT/'native/totals.json').read_text())
        self.assertIn(f"{totals['chart_propositions']:,} of these outer arguments across "
                      f"{totals['chart_applications']:,} applications",notes)
        applied=dict(self.ledger[5][2])
        for key in ('Abelian','Start','OrbitSource'):
            slots=[i in applied.get(name,[[]])[0] for name,args,_ in self.ledger[1]
                   for i,(_,prop,head,_) in enumerate(args) if prop and head.split('.')[-1]==key]
            self.assertTrue(slots)
            counts=f'all {len(slots)}' if all(slots) else f'{sum(slots)} of {len(slots)}'
            if key=='Abelian':
                self.assertIn(counts+' occurrences of commutativity in the form `Abelian`',notes)
            else:
                self.assertIn(f'{counts} occurrences of `{key}`',notes)

    def test_missing_height_theorem_and_record(self):
        name=replay.STATE+'joint_height_recovery'
        data=copy.deepcopy(self.ledger)
        for rows in data[:2]:
            rows.remove(next(row for row in rows if row[0]==name))
        data[4]-=1
        with self.assertRaisesRegex(ValueError,'incomplete or overlapping height inventory'):
            replay.analyze(data,self.prior,native=True)

    def test_compact_height_uses_six_condition_recovery(self):
        # Keep the entire historical closure reachable from height_return.
        # Merely listing the old recovery beside the compact proof must fail.
        data=copy.deepcopy(self.ledger)
        edges={r[0]:r[3] for r in data[0]}
        recovery=replay.STATE+'joint_height_recovery'
        edges[replay.NS+'height_compact'].remove(recovery)
        edges[replay.NS+'height_return'].append(recovery)
        with self.assertRaisesRegex(ValueError,'missing height or compact reconstruction'):
            replay.analyze(data,self.prior,native=True)

    def test_height_index_uses_both_exponent_tests(self):
        # Preserve the compact proof's overall suppliers while breaking
        # the link between the old power test and the new contact indices.
        for name in (replay.STATE+'power_return_iff',replay.ALIAS+'rd_terminal_iff'):
            with self.subTest(name=name):
                data=copy.deepcopy(self.ledger)
                edges={r[0]:r[3] for r in data[0]}
                edges[replay.NS+'height_index'].remove(name)
                edges[replay.NS+'height_compact'].append(name)
                with self.assertRaisesRegex(ValueError,'missing exponent comparison'):
                    replay.analyze(data,self.prior,native=True)

    def test_no_premise_on_model(self):
        self.reject(1,'native_model',lambda r:r[1].append(['p',True,'other',[]]),
                    'native model has a premise')

    def test_quarter_turn_orientation(self):
        # Small Gaussian integers. The third probe exposes the misplaced
        # conjugation even though every real test agrees.
        def pair(a,b,eps):
            return sum(k*x*y.conjugate() for x,y,k in zip(a,b,(1,eps,eps)))
        def wedge(a,b):
            return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
        def pole(a,b,eps,scale=1):
            return tuple(k*(scale*z).conjugate() for z,k in zip(wedge(a,b),(1,eps,eps)))
        e0,e1,e2=(1,0,0),(0,1,0),(0,0,1)
        turn=lambda x:(1j*x[0],x[1],x[2])
        for eps in (-1,1):
            u,v=pole(e0,e1,eps),pole(turn(e0),e1,eps)
            self.assertEqual(pair(e2,u,eps),1)
            self.assertEqual(pair((0,0,1j),u,eps),1j)
            self.assertEqual(pair(u,(0,0,1j),eps),-1j)
            self.assertEqual(v,tuple(-1j*z for z in turn(u)))
            self.assertNotEqual(v,tuple(1j*z for z in turn(u)))
            mixed=pair(e0,turn(e0),eps)*pair(e1,e1,eps)-pair(e0,e1,eps)*pair(e1,turn(e0),eps)
            self.assertNotEqual(pair(u,v,eps),mixed)
            self.assertEqual(pair(u,v,eps),mixed.conjugate())
            for scale in (0,1,1j,2-1j):
                a=pole(e0,e1,eps,scale)
                b=pole(turn(e0),e1,eps,scale)
                self.assertEqual(pair(a,b,eps),scale*scale.conjugate()*mixed.conjugate())

    def test_no_added_projection_or_gram_inputs(self):
        for name in ('gram_triangle_total','gram_triangle_identity','gram_characteristic',
                     'phase_disjoint','projector_total','center_test','projection_trace',
                     'commutator_square','bracket_reading','projector_from_datum','gram_from_datum'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['extra',True,'other',[]]),
                            'unexpected Gram or projection inputs for '+name)

    def test_gram_and_projection_proof_edges(self):
        for name,target in [('gram_triangle_identity','gram_det_expand'),
                            ('gram_triangle_identity','gram_loop_adjoint'),
                            ('phase_example','phase_witness'),('phase_disjoint','phase_cubic'),
                            ('gram_specialization','gram_unit_matrix'),
                            ('gram_characteristic','gram_characteristic_total'),
                            ('projector_total','projector_drop'),('dyad_trace','dyad_diagonal'),
                            ('center_test','scalar_triple'),('turned_trace','centered_trace'),
                            ('projection_dyad','projector_contract'),('projection_trace','dyad_trace'),
                            ('commutator_square','projector_four'),('bracket_spread','bracket_cancel'),
                            ('centered_pair_value','carrier_diff_before'),
                            ('projector_laws','projection_product_gauge')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),
                            'missing Gram or projection proof for '+name)

    def test_no_answer_inside_measurement(self):
        for name,target in [('ProjectionProduct','CarrierTrace'),('GramCharacteristic','RankCubic'),
                            ('BracketSpread','GramCross'),('Projector','OutgoingRatio')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].append(replay.NS+target),'comparison built into '+name)

    def test_independent_lift_premises(self):
        for name in ('chart_action_iff','dual_stabilizer','common_factor','paired_move_iff',
                     'chart_kernel_word','automorphy_shared','automorphy_from_datum'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['assumption',True,'other',[]]),
                            'unexpected motion inputs for '+name)

    def test_motion_proofs(self):
        for name,target in [('full_fixes_origin','infinity_preimage'),('fixed_action','fixed_phase'),
                            ('common_factor','signed_diagonal_sum'),('common_factor','lift_diagonal'),
                            ('paired_move_iff','unit_lift'),('chart_partner','inverse_entry'),
                            ('chart_kernel_word','chart_minus_word'),('chart_cycle','automorphy_cycle'),
                            ('automorphy_laws','dual_stabilizer'),('automorphy_from_datum','automorphy_shared')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),'missing motion proof for '+name)

    def test_single_user_of_each_motion_matcher(self):
        for name in ('chart_moving_loss','origin_test','rank_embed'):
            self.reject(0,'paired_move_iff',lambda r:r[3].append(replay.NS+name+'.match_1'),
                        'incorrect generated matcher')

    def test_curvature_inputs(self):
        for name in ('positive_chart_iff','chart_faces','variation_total','connection_total',
                     'curvature_total','curvature_tensor','ricci_contract','scalar_regular',
                     'ricci_from_datum','curvature_laws','ricci_reconstruct','curvature_closure'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['assumption',True,'other',[]]),
                            'unexpected curvature premises for '+name)

    def test_curvature_proofs(self):
        for name,target in [('positive_chart_iff','normal_read'),('variation_remainder','tilt_increment'),
                            ('connection_secant','connection_cleared'),('curvature_build','response_probed'),
                            ('curvature_tensor','curvature_evaluate'),('tensor_section','curvature_tensor'),
                            ('trace_rank','trace_columns'),('ricci_contract','curvature_rank'),
                            ('scalar_tensor','scalar_contract'),('ricci_weight','ricci_tensor'),
                            ('curvature_weight','area_selection'),('ricci_columns','frame_separates'),
                            ('ricci_back','ricci_columns'),('ricci_tables','ricci_area'),
                            ('curvature_closure','ricci_reconstruct')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),'missing curvature proof for '+name)

    def test_no_formula_assumed(self):
        for name,target,message in [
                ('ricci_from_datum','PlaneDet','circular Ricci coefficient'),
                ('PositiveChart','ChartMetric','domain assumed in positivity'),
                ('CurvatureTensor','SpaceValue','curvature formula built into contraction'),
                ('ScalarTensor','ScalarRead','curvature formula built into contraction'),
                ('RicciBack','ChartBack','inverse columns assumed in comparison')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].append(replay.NS+target),message)

    def test_curvature_columns_and_traces(self):
        from fractions import Fraction as F
        # Check both variables independently over a rational slice. Form the
        # connection from B' G, the curvature from its finite coefficient,
        # and both traces by explicit contraction against columns of B.
        def dot(u,v):
            return sum(i*j for i,j in zip(u,v))
        def add(u,v):
            return tuple(a+b for a,b in zip(u,v))
        def scale(a,u):
            return tuple(a*b for b in u)
        e,f=(F(1),F(0)),(F(0),F(1))
        points=(e,f,(F(0),F(0)),(F(1,2),F(-1,3)),(F(2),F(0)),(F(-1),F(1)))
        seen=set()
        for sign in (-1,1):
            for x in points:
                for y in points:
                    def phi(u):
                        return sign*dot(u,y)
                    d=1+phi(x)
                    def back(v):
                        return scale(d,add(v,scale(phi(v),x)))
                    seen.add((sign,0 if d==0 else 1 if d>0 else -1))
                    if not d:
                        for v in (e,f):
                            self.assertEqual(back(v),(0,0))
                        continue
                    def response(v):
                        return scale(1/d,add(v,scale(-phi(v)/d,x)))
                    def connection(u,v):
                        p=response(v)
                        return add(scale(phi(u),add(p,scale(phi(p),x))),scale(d*phi(p),u))
                    def tensor(u,j,v,l):
                        c=connection(u,v)
                        changed=add(scale(dot(u,j),v),scale(dot(v,j),u))
                        r=scale(sign/d,add(changed,scale(-dot(x,j),c)))
                        self.assertEqual(r,scale(sign,add(scale(dot(response(u),j),v),
                                                         scale(dot(response(v),j),u))))
                        return dot(response(r),l)
                    def ricci(u,j):
                        return sum(tensor(u,j,back(v),v) for v in (e,f))
                    for u in points:
                        self.assertEqual(response(back(u)),u)
                        for j in (e,f):
                            self.assertEqual(ricci(u,j),3*sign*dot(response(u),j))
                            self.assertEqual(ricci(back(u),j),3*sign*dot(u,j))
                            self.assertEqual(tensor(u,u,u,u),2*sign*dot(response(u),u)**2)
                    self.assertEqual(sum(ricci(back(u),u) for u in (e,f)),6*sign)
        self.assertEqual(len(seen),6)

    def test_chart_inputs(self):
        for name in ('column_power','determinant_exponent','area_from_datum','metric_density',
                     'response_remainder','radial_density','tower_laws','weight_word','height_frame_iff',
                     'height_source_select','height_presentation_from_datum','chart_return_from_datum'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['assumed',True,'other',[]]),
                            'unexpected chart inputs for '+name)

    def test_power_precedes_kernel_agreement(self):
        for name,target in [('column_power','tilt_basis'),('area_selection','determinant_exponent'),
                            ('radial_density','radial_normalization'),('weight_word','word_map'),
                            ('response_remainder','response_iff'),('chart_laws','tower_bases'),
                            ('height_frame_iff','height_source_select'),
                            ('height_presentation_iff','height_presentation_recover'),
                            ('chart_return_from_datum','area_agreement')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),'missing chart proof for '+name)
        self.reject(0,'area_from_datum',lambda r:r[3].append(replay.ALIAS+'ac_compact'),
                    'circular power selection')
        self.reject(0,'FirstResponse',lambda r:r[3].append(replay.NS+'Tilt'),
                    'inverse built into first response')

    def test_signed_first_order_formulas(self):
        from fractions import Fraction as F
        # Exact vectors, including pairs with different endpoints and a pole.
        def dot(x,y):
            return sum(a*b for a,b in zip(x,y))
        def add(x,y):
            return tuple(a+b for a,b in zip(x,y))
        def mul(t,x):
            return tuple(t*a for a in x)
        e,f=(F(1),F(0)),(F(0),F(1))
        pts=[e,f,(F(-1),F(0)),(F(1,2),F(-2,5)),(F(0),F(0))]
        for sign in (-1,1):
            for x in pts:
                for y in pts:
                    def phi(v):
                        return sign*dot(v,y)
                    d=1+phi(x)
                    def back(v):
                        return mul(d,add(v,mul(phi(v),x)))
                    a,b=back(e),back(f)
                    self.assertEqual(a[0]*b[1]-a[1]*b[0],d**3)
                    if d==0:
                        self.assertEqual(a,b)
                        continue
                    p=mul(1/d,x)
                    for u in pts:
                        v=mul(1/d,add(u,mul(-phi(u),p)))
                        self.assertEqual(back(v),u)
                        for t in (-1,0,F(1,3),1):
                            self.assertEqual(mul(d+t*phi(u),add(p,mul(t,v))),
                                add(add(x,mul(t,u)),mul(t*t*phi(u),v)))

    def test_frame_inputs(self):
        for name in ('raw_scale','frame_action','shell_limit','companion','turn_build','frame_square',
                     'turn_regenerate','frame_hamiltonian','section_pull','history_pull','event_cycle',
                     'frame_marker','frames_from_datum'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['recurrent',True,'other',[]]),
                            'unexpected frame inputs for '+name)

    def test_recurrence_is_derived(self):
        for name,target in [('turn_build','frame_action'),('companion_unique','frame_separates'),
                           ('raw_scale','raw_cube_match'),('raw_cube_match','raw_radius'),
                           ('frame_action','frame_expansion'),('turn_regenerate','turn_unique'),
                           ('frame_hamiltonian','frame_square'),('history_iff','turn_regenerate'),
                           ('history_pull','section_pull'),('event_cycle','history_four'),
                           ('frame_marker','partner_cells'),('frame_return','event_laws')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),'missing frame proof for '+name)
        for name,target in [('FrameEvent','FourEvents'),('JointPower','FrameEvent')]:
            self.reject(0,name,lambda r:r[3].append(replay.NS+target),'recurrence built into')
        self.reject(0,'frames_from_datum',lambda r:r[3].remove(replay.NS+'frame_laws'),
                    'missing frame recovery')

    def test_raw_two_face_scale(self):
        from fractions import Fraction
        # Include the pole, the origin, points in the open ball, and the exterior.
        def diagonal(r):
            return (1+r)**3, 1/(1-r)**3 if r != 1 else 0
        radii=sorted(set(Fraction(i,j) for i in range(14) for j in range(1,8)))
        for r in radii:
            a,b=diagonal(r)
            self.assertEqual((a==1,b==1),(r==0,)*2)
            self.assertEqual(b==0,r==1)
            self.assertEqual(1-r*r,(1+r)*(1-r))
            if r<1:
                self.assertLessEqual(1-r,1-r*r)
                self.assertLessEqual(1-r*r,2*(1-r))
            for s in radii:
                p,q=diagonal(s)
                self.assertEqual(a*q==p*b,r==s)
                self.assertEqual((p/a)*b==q,p/a==1)

    def test_carried_frame_and_sections(self):
        # Integer complex pairs represent vectors divided by five.
        # Every product stays an exactly representable small integer.
        from itertools import product
        def dot(x,y):
            return sum(a*b.conjugate() for a,b in zip(x,y))
        def turn(x,u,v):
            return tuple(dot(x,v)*a-dot(x,u)*b for a,b in zip(u,v))
        def companion(u,d):
            return -d*u[1].conjugate(),d*u[0].conjugate()
        def neg(x):
            return tuple(-a for a in x)
        def scale(c,x):
            return tuple(c*a for a in x)
        def same_action(u,v,p,q):
            return all(turn(x,u,v)==turn(x,p,q) for x in ((1,0),(0,1)))
        frames=[(5,0),(0,5j),(3,4j),(3j,4),(1+2j,4-2j)]
        labels=[(1,0),(2j,1-1j),(0,0),(2,3j)]
        for u,d in product(frames,(1,1j,-1,-1j)):
            v=companion(u,d)
            self.assertEqual(dot(u,u),25)
            self.assertEqual(dot(v,v),25)
            self.assertEqual(dot(u,v),0)
            self.assertEqual(u[0]*v[1]-u[1]*v[0],25*d)
            self.assertEqual(companion(neg(v),d),u)
            self.assertTrue(same_action(u,v,neg(v),u))
            self.assertEqual(turn(u,u,v),scale(-25,v))
            self.assertEqual(turn(v,u,v),scale(25,u))
            for x,y in product(labels,repeat=2):
                p,q=turn(x,u,v),turn(y,u,v)
                self.assertEqual(turn(p,u,v),scale(-625,x))
                self.assertEqual(dot(p,y),-dot(x,q))
                self.assertEqual(dot(scale(1j,p),y),dot(x,scale(1j,q)))
                self.assertEqual(dot(p,q),625*dot(x,y))
                for sign in (-1,1):
                    # Equal form entries give equal cubed and reciprocal-cubed entries.
                    self.assertEqual(625*(25+sign*dot(x,y)),15625+sign*dot(p,q))
                    self.assertNotEqual(25+sign*dot(x,y),0)

    def test_bound_inputs(self):
        for name in ('form_cauchy','ball_cauchy','compact_cells','partner_cells','ball_range',
                     'compact_packet','compact_overlap','partner_overlap','bounds_from_datum'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['fixed',True,'other',[]]),
                            'unexpected bound inputs for '+name)
        self.reject(0,'TableGap',lambda r:r[3].append(replay.NS+'CellBound'),'circular table gap')

    def test_bound_proofs(self):
        for name,target in [('form_cauchy','drop_zero_iff'),('ball_cauchy','partner_trace'),
                          ('ball_cauchy','diagonal_offset'),('compact_cells','form_cauchy'),
                          ('partner_cells','inverse_loss'),('table_gap','cell_trace'),
                          ('ball_range','inverse_loss'),('compact_packet','compact_disk'),
                          ('unit_orbit','norm_zero'),('shell_value','gram_unique'),
                          ('compact_overlap','cube_amplitude'),('partner_overlap','inverse_amplitude'),
                          ('bound_laws','ball_range')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),'missing bound proof for '+name)
        self.reject(0,'bounds_from_datum',lambda r:r[3].remove(replay.NS+'bound_laws'),
                    'missing bound recovery')

    def test_raw_kernel_bounds(self):
        # Coordinates have common denominator 3. Multiply the signed form
        # by 9 throughout. After extracting its integer parts, use integer
        # operations for the kernel powers and all cleared comparisons.
        from itertools import product
        from fractions import Fraction
        points=list(product((0,1,-1,1j,1+1j,2j,3,-3),repeat=2))
        def norm(x):
            return int(sum(a.real**2+a.imag**2 for a in x))
        zero=False
        for sign in (1,-1):
            domain=points if sign==1 else [x for x in points if norm(x)<9]
            for x,y in product(domain,repeat=2):
                i,j=9+sign*norm(x),9+sign*norm(y)
                a=9+sign*sum(s*t.conjugate() for s,t in zip(x,y))
                re,im=int(a.real),int(a.imag)
                n=re*re+im*im
                self.assertGreater(i*j,0)
                self.assertEqual(n==i*j,x==y)
                if sign==1:
                    self.assertLessEqual(n,i*j)
                    zero=zero or n==0
                else:
                    self.assertGreaterEqual(n,i*j)
                    distance=norm(tuple(s-t for s,t in zip(x,y)))
                    self.assertEqual(n-i*j,i*distance+(re-i)**2+im**2)
                r,s=re**3-3*re*im**2,3*re*re*im-im**3
                d,e=i**3,j**3
                if sign==-1:
                    # Multiply each reciprocal by d*e*n^3.
                    d,e,r,s=e*n**3,d*n**3,r*d*e,-s*d*e
                det=d*e-r*r-s*s
                loss=d+e-2*r
                self.assertEqual(d*loss,det+(r-d)**2+s*s)
                self.assertEqual(Fraction(r*r+s*s,d*e),Fraction(n,i*j)**(3*sign))
                self.assertGreaterEqual(det,0)
                self.assertEqual(det==0,x==y)
                self.assertEqual(loss<=0,x==y)
        self.assertTrue(zero)

    def test_packet_ranges(self):
        from fractions import Fraction
        for n in range(1,50):
            for k in range(1,n+1):
                t=Fraction(n,k)
                squared_radius=1-1/t
                self.assertGreaterEqual(squared_radius,0)
                self.assertLess(squared_radius,1)
                self.assertEqual(1/(1-squared_radius),t)
                self.assertEqual((1-squared_radius)**3,1/t**3)
                self.assertEqual(squared_radius==0,n==k)
        # Rational points in the compact disk including the boundary.
        for n in range(1,12):
            for k in range(n+1):
                a=Fraction(2*n*k,n*n+k*k)
                residual=Fraction(n*n-k*k,n*n+k*k)
                self.assertEqual(a*a+residual*residual,1)

    def test_cycle_inputs(self):
        for name in ('cycle_domain','cycle_scale','cycle_reverse','based_triangles','cycle_norm',
                     'compact_holonomy','partner_holonomy','insertion_iff','cycles_from_datum'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['fixed',True,'other',[]]),
                            'unexpected cycle inputs for '+name)
        self.reject(0,'MirrorInsertion',lambda r:r[3].append(replay.NS+'MirrorReading'),
                    'circular cycle or insertion definition')

    def test_cycle_suppliers(self):
        for name,target,message in [
                ('cycle_domain','word_lift','missing signed walk proof'),
                ('cycle_descent','closed_telescope','missing signed walk proof'),
                ('cycle_reverse','word_adjoint','missing signed walk proof'),
                ('based_triangles','reindex_product','missing signed walk proof'),
                ('normalized_word','root_product','missing normalized kernel proof'),
                ('compact_holonomy','word_cube','missing normalized kernel proof'),
                ('partner_holonomy','inverse_ratio','missing normalized kernel proof'),
                ('cycle_norm','word_zip','missing oriented triangle test'),
                ('mirror_triangle','triangle_insert','missing oriented triangle test'),
                ('mirror_triangle','triangle_force','missing oriented triangle test'),
                ('cycle_laws','ball_cycle','missing cycle recovery'),
                ('cycles_from_datum','cycle_laws','missing cycle recovery')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),message)

    def test_closed_walk_arithmetic(self):
        # Cross multiply the unnormalized edge products. These small Gaussian
        # integers stay exactly representable, including all intermediate values.
        import math
        pts = [(3,0,0),(3,1,1j),(3,1+1j,1)]
        scales = [1j,1-1j,-1]
        for sign in (1,-1):
            def form(a,b):
                return a[0]*b[0].conjugate()+sign*sum(x*y.conjugate() for x,y in zip(a[1:],b[1:]))

            def parts(points,word):
                pairs = list(zip(word,word[1:]+word[:1]))
                num = math.prod(form(points[i],points[j]) for i,j in pairs)
                den = math.prod(form(points[i],points[i]) for i in word)
                return num,den

            scaled = [tuple(k*x for x in a) for k,a in zip(scales,pts)]
            star = [tuple(x.conjugate() for x in a) for a in pts]
            for word in ([1],[1,2],[0,1,2],[0,1,2,1,2],[2,0,2,1,1,0]):
                n,d = parts(pts,word)
                self.assertNotEqual(n,0)
                self.assertGreater(d.real,0)
                a,b = parts(scaled,word)
                self.assertEqual(a*d,b*n)
                self.assertEqual(parts(star,word),(n.conjugate(),d))
                mixed = [form(pts[i],pts[j]) for i,j in zip(word,word[1:]+word[:1])]
                self.assertEqual(abs(n.real)**2+abs(n.imag)**2,
                                 math.prod((z*z.conjugate()).real for z in mixed))
                # The denominator of the normalized kernel product is the
                # diagonal product. Use exact powers on the cleared integers.
                def cube(z):
                    x,y = int(z.real),int(z.imag)
                    return x**3-3*x*y*y,3*x*x*y-y**3
                a,b = 1,0
                for z in mixed:
                    c,f = cube(z)
                    a,b = a*c-b*f,a*f+b*c
                self.assertEqual((a,b),cube(n))
                self.assertEqual(int(d.real)**3,math.prod(int(form(pts[i],pts[i]).real)**3 for i in word))
                # Check the fan identity edge by edge with nonconstant spokes.
                for i,j in zip(word,word[1:]+word[:1]):
                    r = 1
                    x,y = parts(pts,[r,i,j])
                    p,q = parts(pts,[r,i])
                    self.assertEqual(x*q*form(pts[j],pts[j])*form(pts[i],pts[r]),
                                     y*p*form(pts[i],pts[j])*form(pts[j],pts[r]))

    def test_insertion_boundary(self):
        for point,expected in [((1,1,1),True), ((1j,2j,-3j),True),
                               ((1,1,1j),False), ((1,1j,0),False)]:
            a = point[0]
            d = sum(z*z.conjugate() for z in point)
            mixed = sum(z*z for z in point)
            self.assertEqual(a.conjugate()**2*mixed==a*a.conjugate()*d,expected)
            self.assertEqual(mixed*mixed.conjugate()==d*d,expected)

    def test_mirror_suppliers(self):
        for name,target,message in [
                ('gram_reverse','gram_transpose','missing Gram transport'),
                ('gram_scale','cross_diagonal','missing Gram transport'),
                ('gram_transpose','fraction_star','missing Gram transport'),
                ('mirror_column','mirror_factor','missing mirror quadrance proof'),
                ('mirror_energy','exterior_energy','missing mirror quadrance proof'),
                ('mirror_value','mirror_rescale','missing mirror quadrance proof'),
                ('reversal_laws','mirror_examples','missing signed reversal recovery')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),message)

    def test_mirror_inputs(self):
        self.reject(0,'MirrorReading',lambda r:r[3].append(replay.NS+'SymmetricRead'),
                    'circular mirror measurement')
        for name in ('gram_domain','gram_chart','gram_scale','mirror_exists','mirror_exact','mirror_value'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['self',True,'other',[]]),
                            'unexpected mirror inputs for '+name)

    def test_mirror_minors(self):
        # All intermediate real and imaginary parts are small integers.
        values=(0,1,-1,1j,1+1j,2-1j)
        for a in values[1:]:
            for b in values:
                for c in values:
                    def energy(v):
                        d=sum((x*x.conjugate()).real for x in v)
                        z=sum(x*x for x in v)
                        n=sum((x*y.conjugate()-y*x.conjugate()).imag**2
                              for x,y in ((v[0],v[1]),(v[1],v[2]),(v[2],v[0])))
                        self.assertEqual(n,d*d-(z*z.conjugate()).real)
                        return n,d*d
                    n,d=energy((a,b,c))
                    self.assertEqual(n==0,(b*a.conjugate()).imag==(c*a.conjugate()).imag==0)
                    for l in (1j,1-2j,-3):
                        r,s=energy((l*a,l*b,l*c))
                        self.assertEqual(n*s,d*r)

    def test_pencil_suppliers(self):
        for name,target,message in [
                ('lift_scale',replay.NS+'join_ray_iff','missing line or lift'),
                ('cross_matrix',replay.NS+'hp_volume_mulVec','missing line or lift'),
                ('cross_transverse',replay.NS+'transverse_scale','missing line or lift'),
                ('pencil_at',replay.NS+'cross_lifts','missing pencil polarity'),
                ('complement_eval',replay.ALIAS+'hp_lagrange_minor','missing pencil polarity'),
                ('complement_live',replay.NS+'polar_pivot','missing pencil polarity'),
                ('pencil_conjugate',replay.NS+'complement_member','missing pencil polarity'),
                ('pencil_chart',replay.NS+'pencil_unique','missing pencil recovery'),
                ('pencil_turn',replay.ALIAS+'an_quarter','missing pencil recovery')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].remove(target),message)

    def test_pencil_denominators_and_inputs(self):
        self.reject(0,'PencilCross',lambda r:r[3].append(replay.NS+'ScaledPole'),
                    'circular pencil definition')
        for name in ('cross_domain','pencil_conjugate','pencil_turn','pencil_chart','complement_laws'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['nonnull',True,'other',[]]),
                            'unexpected pencil inputs for '+name)

    def test_pencil_polarity_on_null_and_regular_points(self):
        def pair(x,y,eps):
            return sum(t*a*b.conjugate() for a,b,t in zip(x,y,(1,eps,eps)))
        def cross(a,b):
            return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))
        def det(p,x,y):
            return sum(i*j for i,j in zip(cross(p,x),y))
        def pole(p,x,eps):
            return tuple(t*a.conjugate() for a,t in zip(cross(p,x),(1,eps,eps)))
        def shift(p,x,k):
            return tuple(a+k*b for a,b in zip(x,p))
        for eps in (1,-1):
            # p has negative diagonal on the second face. c and d are
            # isotropic there and the line reading is nonreal.
            p=(0,0,1)
            a,b,c,d=(0,1,0),(1,0,0),(1j,1,0),(1,1,0)
            self.assertEqual(pair(c,c,eps)==0,eps<0)
            def products(points):
                x,y,z,t=points
                return det(p,z,x)*det(p,t,y),det(p,z,y)*det(p,t,x)
            for points in ((a,b,c,d),(a,b,a,d),(a,b,b,d),(a,b,c,a)):
                poles=[pole(p,x,eps) for x in points]
                for x,rx in zip(points,poles):
                    for probe in (a,b,c,d,p,(1+1j,2,3-2j)):
                        self.assertEqual(det(p,probe,rx),pair(p,p,eps)*pair(probe,x,eps))
                base=products(points)
                both=products(poles)
                self.assertEqual(both,tuple(z.conjugate() for z in base))
                self.assertEqual(products([shift(p,x,k) for x,k in zip(poles,(1,1j,2-3j,0))]),both)
            self.assertEqual(products((a,b,c,d)),(-1j,-1))
            self.assertEqual(products((a,b,a,d))[0],0)
            self.assertEqual(products((a,b,b,d))[1],0)
            self.assertEqual(products((a,b,c,a))[1],0)

    def test_compact_and_bisector_suppliers(self):
        for name,target,message in [
                ('compact_column_iff',replay.NS+'hs_projection','missing compact incidence'),
                ('real_quadrance',replay.ALIAS+'hp_binet','missing compact incidence'),
                ('exchanged_minor',replay.ALIAS+'hp_cross_pair','missing compact incidence'),
                ('bisector_iff',replay.NS+'bisector_gap','incomplete signed bisector'),
                ('bisector_descend',replay.NS+'polar_row_iff','incomplete signed bisector'),
                ('bisector_image',replay.ALIAS+'hs_preserving_rigid','incomplete signed bisector'),
                ('bisectors_from_datum',replay.NS+'bisector_laws','missing bisector recovery')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].remove(target),message)

    def test_bisector_does_not_assume_a_normalized_reading(self):
        self.reject(0,'BisectorValue',lambda r:r[3].append(replay.ALIAS+'hs_read'),
                    'incomplete signed bisector')
        for name in ('bisector_projective','bisector_image','bisector_laws','bisector_total'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['assumed',True,'other',[]]),
                            'unexpected premises for '+name)

    def test_null_probe_bisector_scales_on_both_faces(self):
        def pair(x,y,sign):
            return sum(e*a*b.conjugate() for a,b,e in zip(x,y,(1,sign,sign)))
        def value(x,a,b,sign):
            def term(a,b):
                return pair(x,a,sign)*pair(a,x,sign)*pair(b,b,sign)
            return term(a,b)-term(b,a)
        def scale(x,k):
            return tuple(k*a for a in x)
        # A null probe on the negative face still has a polynomial value.
        x=(1,1j,0)
        self.assertEqual(pair(x,x,-1),0)
        for sign in (-1,1):
            for a,b in [((1,0,0),(0,1,0)), ((1,0,0),(1,0,1j)), ((0,1,0),(0,0,1))]:
                v=value(x,a,b,sign)
                for p,q,r in [(1j,2-1j,1+2j),(0,2,1),(2,0,3),(3,1,0)]:
                    m=p*q*r
                    self.assertEqual(value(scale(x,p),scale(a,q),scale(b,r),sign),
                                     m*m.conjugate()*v)
        self.assertNotEqual(value(x,(1,0,0),(0,1,0),-1),0)

    def test_projective_suppliers(self):
        for name,target,message in [
                ('projective_from_datum','projective_laws','missing projective recovery'),
                ('polar_row_iff','polar_factor','incomplete incidence'),
                ('join_line_iff','join_ray_iff','incomplete incidence'),
                ('join_of_span','join_combination','incomplete incidence'),
                ('volume_classification','volume_all','incomplete volume classification'),
                ('volume_flip','volume_exchange','incomplete volume classification'),
                ('volume_spread','volume_polar','missing volume comparison'),
                ('volume_gram','hp_gram_total','missing volume comparison'),
                ('volume_motion','hp_unitary_covariance','incomplete signed covariance'),
                ('side_vertex','side_ratio','incomplete signed covariance')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].remove(replay.NS+target),message)

    def test_incidence_and_volume_do_not_assume_the_conclusion(self):
        for name,target,message in [
                ('SamePolar',replay.ALIAS+'hs_smul','incomplete incidence'),
                ('AlternatingVolume',replay.NS+'hp_det','incomplete volume classification')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(target),message)

    def test_no_extra_projective_premise(self):
        for name in ['polar_row_iff','volume_classification','volume_gram','projective_laws']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['assumed',True,'other',[]]),
                            'unexpected premises for '+name)

    def test_projection_recovery_uses_real_suppliers(self):
        for name,target,message in [
                ('projection_from_datum',replay.NS+'projection_laws','incomplete projection recovery'),
                ('residual_gram',replay.NS+'hs_residual_gram','missing signed projection'),
                ('polar_sides',replay.ALIAS+'hp_incidence','missing signed projection'),
                ('polar_minimum',replay.NS+'compact_incident_point','missing compact minimum'),
                ('compact_drop_gap',replay.NS+'drop_zero_iff','missing compact minimum'),
                ('drop_second',replay.NS+'drop_mixed','missing compact minimum')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].remove(target),message)

    def test_projection_premises(self):
        for name in ('polar_minimum','polar_least_iff','residual_gram','projection_laws'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(r[1][-1] if name!='polar_least_iff'
                            else r[1][-2]),'unexpected premises for '+name)

    def test_mirror_observations_use_no_reality_input(self):
        self.reject(0,'SymmetricRead',lambda r:r[3].append(replay.ALIAS+'am_star'),
                    'circular mirror observation')

    def test_opposite_probes_required(self):
        self.reject(0,'mirror_laws',lambda r:r[3].remove(replay.NS+'mirror_distance'),
                    'incomplete mirror proof')

    def test_metric_only_datum(self):
        self.reject(1,'metric_from_datum',lambda r:r[1].append(['distance',True,'other',[]]),
                    'incomplete metric recovery')

    def test_no_direct_pair_in_measurements(self):
        self.reject(0,'MeasuredPair',lambda r:r[3].append(replay.ALIAS+'ap_value'),
                    'pairing used directly in polarization')

    def test_only_datum(self):
        self.reject(1,'native_from_datum',lambda r:r[1].append(['p',True,'other',[]]),
                    'unexpected native datum requirement')

    def test_universal_is_independent(self):
        self.reject(0,'native_from_datum',lambda r:r[3].append(replay.NS+'native_model'),
                    'native arithmetic depends on example')

    def test_no_lattice_in_definition(self):
        for name in ['Turn','Gaussian','NormAt','LatticeUnit','PrimeEquation']:
            with self.subTest(name=name):
                self.reject(0,'Generated',lambda r:r[3].append(replay.NS+name),
                            'generation assumes its target')

    def test_contact_only(self):
        for name,extra in [('Interchange',replay.ALIAS+'am_mul'),
                           ('RootMotion',replay.NS+'Turn'),
                           ('Visit',replay.NS+'Phase'),
                           ('Walk',replay.NS+'Gaussian')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(extra),
                            'unexpected motion dependencies for '+name)

    def test_no_supplied_motion(self):
        for name in ['root_exists','frame_cases','root_selected','outside_lattice','orbit_laws']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'RootMotion',[]]),
                            'unexpected premises for '+name)

    def test_no_arithmetic_in_return_tests(self):
        for name,extra in [('ImmediateImage',replay.NS+'PrimeEquation'),
                           ('StrictPart',replay.NS+'Atom'),
                           ('Moved',replay.ALIAS+'am_mul'),
                           ('Matches',replay.ALIAS+'ap_value'),
                           ('Clears',replay.NS+'Node')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(extra),
                            'unexpected motion dependencies for '+name)

    def test_no_supplied_denominator(self):
        for name in ['prime_motion','image_realization','walk_images','contact_example']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'Node',[]]),
                            'unexpected premises for '+name)

    def test_contact_statement(self):
        def contaminate(row):
            row[3].append(replay.NS+'PrimeEquation')
            row[4].append(replay.NS+'PrimeEquation')
        self.reject(0,'contact_example',contaminate,'unexpected contact statement')

    def test_contact_example_is_universal(self):
        self.reject(0,'contact_example',lambda r:r[3].append(replay.NS+'native_model'),
                    'contact result bypassed general proof')

    def test_no_arithmetic_input(self):
        for name in ['numbers_from_datum','contact_product','turns_from_datum','factors_from_datum','forced_turns','levels_from_datum','readings_from_datum',
                     'probe_from_datum','axis_from_datum','height_from_datum','euler_from_datum',
                     'registers_from_datum']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'EuclideanLaws',[]]),
                            'unexpected arithmetic inputs for '+name)

    def test_no_supplied_factorization(self):
        for name in ['factor_exists','factor_laws','factor_unique','factor_class']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'FactorLaws',[]]),
                            'unexpected premises for '+name)

    def test_removal_independent_of_factorization(self):
        for name,extra in [('OrderAt','Factorization'),('Factorization','OrderAt')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(replay.NS+extra),
                            'factorization and removal definitions must be independent')

    def test_factor_search_independent_of_uniqueness(self):
        self.reject(0,'factor_exists',lambda r:r[3].append(replay.NS+'order_unique'),
                    'factor existence uses uniqueness')

    def test_prime_splitting_uses_bound(self):
        self.reject(0,'prime_or_split',lambda r:r[3].remove(replay.NS+'grid_bound'),
                    'incomplete constructive factor search')

    def test_factorization_uses_both_turns(self):
        self.reject(0,'factor_unique',lambda r:r[3].remove(replay.NS+'order_change'),
                    'incomplete factor uniqueness')

    def test_euler_data_does_not_supply_a_product(self):
        for extra in ('OrderAt','Factorization','Represents','PrimeSupport'):
            with self.subTest(extra=extra):
                self.reject(0,'EulerData',lambda r:r[3].append(replay.NS+extra),
                            'composite supplied in count data')

    def test_euler_realization_builds_the_product(self):
        self.reject(0,'euler_realize',lambda r:r[3].remove(replay.NS+'insert_power'),
                    'missing independent product construction')
        for extra in ('factor_exists','factor_euler'):
            with self.subTest(extra=extra):
                self.reject(0,'euler_realize',lambda r:r[3].append(replay.NS+extra),
                            'missing independent product construction')

    def test_euler_correspondence_needs_each_branch(self):
        for name,parts in [('euler_iff',('euler_realize','factor_euler')),
                           ('euler_laws',('euler_iff','euler_class','euler_multiply',
                                          'prime_parents','prime_parents_norm'))]:
            for part in parts:
                with self.subTest(name=name,part=part):
                    self.reject(0,name,lambda r:r[3].remove(replay.NS+part),
                                'missing count correspondence')

    def test_euler_no_supplied_representation(self):
        for name in ('euler_realize','euler_iff','euler_laws'):
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'Represents',[]]),
                            'unexpected premises for '+name)

    def test_parent_and_count_premises(self):
        args={n:a for n,a,_ in self.ledger[1]}
        frame=['rw_marked','DistinctAxis','Turn']
        product=['PrimeEquation','PrimeEquation','am_mul']
        for name,extra in {
            'prime_parent_factor':['PrimeEquation','Gaussian','am_mul']+product,
            'prime_parents_norm':product+product,
            'prime_parents':['forall']+product,
            'factor_euler':['Factorization'],
            'insert_power':['PrimeEquation','Gaussian','Not','forall','rc_count'],
            'euler_class':['Turn','forall','Represents','Represents'],
            'euler_multiply':['Represents','Represents','am_mul'],
        }.items():
            with self.subTest(name=name):
                heads=[p[2].split('.')[-1] for p in args[replay.NS+name] if p[1]]
                self.assertEqual(heads,frame+extra)

    def test_euler_is_independent_of_models(self):
        edges={n:set(ds) for n,_,_,ds,_ in self.ledger[0]}
        deps=replay.dependency_closure(edges,[replay.NS+'euler_from_datum'])
        examples={replay.NS+n for n in ('native_model','common_model','model_book','exchange_model')}
        examples.update(replay.ALIAS+n for n in ('hs_response_exists','hs_separated_entry','hs_model_base'))
        self.assertFalse(deps & examples)

    def test_euler_proof_links(self):
        # These suppliers also occur elsewhere in the closure. Check the
        # particular proofs using them, including both parent results.
        edges={n:set(ds) for n,_,_,ds,_ in self.ledger[0]}
        for name,parts in {
            'prime_parent_factor':('prime_divides_product','prime_match','cofactor_class'),
            'prime_parents':('prime_parent_factor','image_cover','parent_transport','cover_iff'),
            'prime_parents_norm':('prime_parent_factor',),
            'factor_euler':('order_associate','order_divides','finite_prime_support'),
            'insert_power':('order_raise','order_preserved'),
            'euler_class':('factor_class','same_image_iff'),
            'euler_multiply':('order_mul','order_total'),
            'euler_from_datum':('euler_laws',),
            'apply_frame':('euler_laws',),
            'registers_of_ongoing':('euler_laws',),
        }.items():
            with self.subTest(name=name):
                self.assertLessEqual({replay.NS+x for x in parts},edges[replay.NS+name])

    def test_depth_predicates_are_geometric(self):
        for name,extra in [('FullMark','LatticeUnit'),('CoverStep','PrimeEquation'),
                           ('CoverImage','Divides'),('Depth','Grade'),
                           ('FiniteImages','PrimeSupport'),('SameImage','Associate')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(replay.NS+extra),
                            'unexpected motion dependencies for '+name)

    def test_level_laws_no_counts(self):
        self.reject(0,'LevelLaws',lambda r:r[3].append(replay.ALIAS+'rc_count'),
                    'arithmetic in level statement')

    def test_grade_and_depth_independent(self):
        self.reject(0,'Grade',lambda r:r[3].append(replay.NS+'Depth'),
                    'prime count assumes depth')

    def test_no_supplied_depth_or_predecessors(self):
        for name in ['grade_total','grade_unique','depth_laws','finite_parents']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'LevelLaws',[]]),
                            'unexpected premises for '+name)

    def test_cell_inputs(self):
        for extra in [replay.NS+'PrimeEquation',replay.ALIAS+'am_star',replay.NS+'NormAt']:
            with self.subTest(extra=extra):
                self.reject(0,'CellRatio',lambda r:r[3].append(extra),'extra input in cell ratio')

    def test_reciprocal_without_ball_or_prime(self):
        for extra in ['ball_read','PrimeEquation']:
            with self.subTest(extra=extra):
                self.reject(0,'two_ratios',lambda r:r[3].append(replay.NS+extra),
                            'primeness or ball reading in reciprocal recovery')

    def test_ball_without_lattice(self):
        self.reject(0,'ball_read',lambda r:r[3].append(replay.NS+'Gaussian'),
                    'ball comparison recovery')

    def test_direction_constructs_root(self):
        self.reject(0,'normalize',lambda r:r[3].remove(replay.ALIAS+'rr_root'),
                    'missing positive normalization')

    def test_readings_have_no_extra_premise(self):
        for name in ['reading_laws','normalize','direction_unique','first_direction']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'Direction',[]]),
                            'unexpected premises for '+name)

    def test_probe_pin_needs_no_frame(self):
        self.reject(0,'probe_pin',lambda r:r[3].append(replay.ALIAS+'rw_marked'),
                    'geometry in axis separation')

    def test_axis_request_has_no_frame(self):
        for name in (replay.ALIAS+'hs_rebuild',replay.ALIAS+'sgl_frame',
                     replay.DISTINCT_AXIS,replay.ALIAS+'ent_same'):
            with self.subTest(name=name):
                self.reject(0,'AxisReturn',lambda r:r[3].append(name),
                            'assumed geometry or orientation in axis test')

    def test_axis_recovery_does_not_select_first(self):
        self.reject(0,'axis_recover',lambda r:r[3].append(replay.ALIAS+'hs_exact_criterion'),
                    'imported frame or forward selection in axis recovery')

    def test_axis_recovery_needs_comparison_transport(self):
        self.reject(0,'labels_return',lambda r:r[3].remove(replay.ALIAS+'ir_carry_push_sum'),
                    'missing return calculation')

    def test_axis_turns_keep_unit(self):
        self.reject(0,'axis_turns',lambda r:r[3].append(replay.NS+'forced_turns'),
                    'turns must use the recovered mark')

    def test_axis_height_and_euler_results_are_applied(self):
        for name in ('axis_turns','height_return','euler_laws'):
            with self.subTest(name=name):
                data=copy.deepcopy(self.ledger)
                data[5][2]=[a for a in data[5][2] if a[0]!=replay.NS+name]
                with self.assertRaisesRegex(ValueError,'incomplete application '+name):
                    replay.analyze(data,self.prior,native=True)

    def test_small_record_independent_of_selected_tables(self):
        self.reject(0,'small_member_rule',lambda r:r[3].append(replay.ALIAS+'hs_member_write'),
                    'incomplete small table counterexample')

    def test_probe_recovery_is_independent(self):
        for extra in ('probe_return','probe_match','probe_from_datum'):
            with self.subTest(extra=extra):
                self.reject(0,'probe_recover',lambda r:r[3].append(replay.NS+extra),
                            'forward solution in probe recovery')

    def test_no_solution_in_probe_request(self):
        self.reject(0,'ProbeReturn',lambda r:r[3].append('Concise.ContactInput.datum'),
                    'assumed solution in probe return')

    def test_no_example_in_recovery(self):
        self.reject(0,'registers_recover',lambda r:r[3].append(replay.NS+'common_model'),
                    'construction in record recovery')

    def test_read_does_not_construct(self):
        self.reject(0,'book_read',lambda r:r[3].append(replay.NS+'model_book'),
                    'circular book reading')

    def test_extended_record(self):
        self.reject(0,'return_replay',lambda r:r[3].append(replay.NS+'model_book'),
                    'incomplete or circular book return')
        data=copy.deepcopy(self.ledger)
        data[5][4].pop()
        with self.assertRaisesRegex(ValueError,'incomplete book return'):
            replay.analyze(data,self.prior,native=True)

    def test_comparison_requires_both_source_proofs(self):
        for name,target in [('chart_compare','OrbitSource.height_unique'),
                            ('chart_compare','OrbitSource.incidence_same'),
                            ('chart_compare','OrbitSource.marks'),
                            ('chart_factor','factor_of_form')]:
            with self.subTest(name=name,target=target):
                self.reject(0,name,lambda row:row[3].remove(replay.STATE+target),
                            'unproved chart comparison')

    def test_start_and_source_exceptions_are_accounted_for(self):
        applied=dict(self.ledger[5][2])
        exceptions=set()
        for name,args,_ in self.ledger[1]:
            filled=applied.get(name,([],[],[]))[0]
            for i,(_,is_prop,head,_) in enumerate(args):
                if is_prop and head in {replay.STATE+'Start',replay.STATE+'OrbitSource'} and i not in filled:
                    exceptions.add((name,head))
        expected={(replay.STATE+'factor_of_form',replay.STATE+'Start'),
                  (replay.ALIAS+'pure_back_flip',replay.STATE+'Start')}
        expected.update((replay.STATE+'OrbitSource.'+name,replay.STATE+'OrbitSource')
                        for name in ['height_unique','incidence_same','marks'])
        self.assertEqual(exceptions,expected)
        proofs={name:set(deps) for name,_,_,deps,_ in self.ledger[0]}
        sources=('chart_compare','chart_factor','joined_returns')
        for name,_ in exceptions:
            self.assertTrue(any(name in proofs[replay.NS+key] for key in sources))
        for key in ('chart_records','joined_returns'):
            args=next(row[1] for row in self.ledger[1] if row[0]==replay.NS+key)
            self.assertEqual(applied[replay.NS+key][0],list(range(len(args))))

    def test_projection_order(self):
        data=copy.deepcopy(self.ledger)
        paths=data[5][5][0]
        paths[0][1],paths[-1][1]=paths[-1][1],paths[0][1]
        with self.assertRaisesRegex(ValueError,'incorrect projection path'):
            replay.analyze(data,self.prior,native=True)

    def test_projection_must_supply_the_frame_proofs(self):
        for proof in ('frame_chart','frame_walk'):
            with self.subTest(proof=proof):
                data=copy.deepcopy(self.ledger)
                data[5][5][1].remove(replay.NS+proof)
                with self.assertRaisesRegex(ValueError,'mismatched projected proof inputs'):
                    replay.analyze(data,self.prior,native=True)

    def test_projection_routes_form_a_complete_binary_tree(self):
        paths,uses=self.ledger[5][5]
        self.assertEqual(len(paths),self.ledger[4])
        self.assertEqual(len(uses),len(self.ledger[5][2]))
        self.assertEqual(set(uses),set(dict(self.ledger[5][2])))
        from fractions import Fraction
        cursor=Fraction(0)
        for _,bits in paths:
            self.assertEqual(cursor,Fraction(int(bits,2),1<<len(bits)))
            cursor+=Fraction(1,1<<len(bits))
        self.assertEqual(cursor,1)

    def test_observation_does_not_assume_a_solution(self):
        self.reject(0,'ObservedPair',lambda r:r[3].append(replay.ALIAS+'hs_ongoing'),
                    'assumed solution in observation test')

    def test_replay_does_not_replace_the_model(self):
        self.reject(0,'roster_return',lambda r:r[3].append(replay.NS+'common_model'),
                    'missing or circular roster recovery')
        self.reject(0,'roster_read',lambda r:r[3].append(replay.NS+'refold'),
                    'missing or circular roster recovery')

    def test_source_is_recovered_on_the_displayed_chart(self):
        self.reject(0,'frame_chart',lambda r:r[3].remove(replay.STATE+'ReturnsAt.source'),
                    'missing source on displayed chart')
        book=self.ledger[5]
        self.assertEqual(book[3][-1],['Table K F','forall'])
        slots=[h.split('.')[-1] for _,h in book[3]]
        used=[mapping for _,(_,_,mapping) in book[2] if slots.index('OrbitSource') in mapping]
        self.assertTrue(used)
        self.assertTrue(all(len(slots)-1 in m for m in used))

    def test_walk_is_derived(self):
        rows={n:bs for n,bs,_ in self.ledger[1]}
        book=self.ledger[5]
        self.assertEqual(book[3][-3:-1],[['frame_walk','forall'],['Walk M H o','forall']])
        spec=dict(book[2])
        # The conclusion is quantified over x. Its point is arbitrary.
        n=replay.NS+'frame_walk'
        self.assertEqual([b[:2] for i,b in enumerate(rows[n]) if i not in spec[n][0]],
                         [['x',False]])
        n=replay.NS+'edge_return'
        fixed,_,mapping=spec[n]
        vals={rows[n][i][0]:j for i,j in zip(fixed,mapping)}
        self.assertEqual(vals['eq'],len(book[3])-3)
        self.assertEqual(vals['S'],len(book[3])-2)

    def test_direct_return_applications(self):
        for name in replay.return_inputs():
            with self.subTest(name=name):
                self.reject(0,'joined_returns',lambda r:r[3].remove(name),
                            'missing joint datum application')

    def test_returns_are_recorded(self):
        self.reject(0,'registers_of_ongoing',lambda r:r[3].remove(replay.NS+'joined_returns'),
                    'missing joint datum application')

    def test_four_extra_datum_inputs(self):
        args={n:bs for n,bs,_ in self.ledger[1]}
        applications=dict(self.ledger[5][2])
        partial=set()
        for n,bs in args.items():
            for i,a in enumerate(bs):
                if a[2]!='Concise.ContactInput.datum':
                    continue
                fixed,_,mapping=applications[n]
                self.assertEqual(dict(zip(fixed,mapping))[i],19)
                if len(fixed)<len(bs):
                    partial.add(n)
        self.assertEqual(partial,set(replay.return_inputs()))
        joined=replay.NS+'joined_returns'
        self.assertEqual(applications[joined][0],list(range(len(args[joined]))))

    def test_no_common_model_premise(self):
        self.reject(1,'common_model',lambda r:r[1].append(['h',True,'other',[]]),
                    'common model has a premise')

    def test_joint_size(self):
        data=copy.deepcopy(self.ledger)
        data[5][0]-=1
        with self.assertRaisesRegex(ValueError,'wrong joint inventory'):
            replay.analyze(data,self.prior,native=True)

    def test_no_missing_datum_instance(self):
        data=copy.deepcopy(self.ledger)
        data[5][2]=[a for a in data[5][2] if a[0]!=replay.NS+'forced_turns']
        with self.assertRaisesRegex(ValueError,'missing original datum application'):
            replay.analyze(data,self.prior,native=True)

    def test_cannot_substitute_different_premise(self):
        data=copy.deepcopy(self.ledger)
        item=dict(data[5][2])[replay.NS+'forced_turns']
        item[1][0][1]=2
        item[2][-1]=20
        with self.assertRaisesRegex(ValueError,'incompatible frame specialization'):
            replay.analyze(data,self.prior,native=True)

    def test_applied_cover_keeps_input(self):
        names={row[0]:row[1] for row in self.ledger[1]}
        inst=dict(self.ledger[5][2])
        n=replay.NS+'edge_return'
        remaining=[a[2] for i,a in enumerate(names[n]) if a[1] and i not in inst[n][0]]
        self.assertIn(replay.NS+'CoverStep',remaining)
        self.assertNotIn(replay.ALIAS+'rw_marked',remaining)

    def test_no_supplied_turn(self):
        self.reject(1,'orientation_laws',lambda r:r[1].append(['t',True,replay.NS+'Turn',[]]),
                    'unexpected premises for orientation_laws')

    def test_no_foreign_counts(self):
        self.reject(0,'numbers_from_datum',lambda r:r[3].append('Nat'),
                    'external Nat in universal proof')

    def test_turn_before_counting(self):
        # The forward frame conversion in Selection.lean and the turn
        # construction can be checked without any number domain.
        edges={n:set(ds) for n,_,_,ds,_ in self.ledger[0]}
        deps=replay.dependency_closure(edges,[replay.ALIAS+'hs_exact_criterion',
            replay.NS+'root_exists',replay.NS+'root_period',replay.NS+'advance_step'])
        self.assertTrue({replay.ALIAS+n for n in ('op_prior','rw_comparison','an_quarter')} <= deps)
        self.assertTrue(deps.isdisjoint({replay.ALIAS+'rc_count',replay.NS+'Whole',
            replay.NS+'Gaussian',replay.ALIAS+'hs_two_turns',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.TableSelected','Nat'}))
        self.assertFalse(any(n.startswith('Nat.') for n in deps))

    def test_direct_turns_no_period_filter(self):
        for extra in [replay.ALIAS+'rc_count',replay.NS+'Gaussian',
                      'Concise.NativeIncidenceDiagram.LocalBook.Profile.TableSelected']:
            with self.subTest(extra=extra):
                self.reject(0,'forced_turns',lambda r:r[3].append(extra),
                            'count or period filter in direct turn proof')

    def test_relational_turn_statement(self):
        def add_scalar(row):
            row[3].append(replay.ALIAS+'am_mul')
            row[4].append(replay.ALIAS+'am_mul')
        self.reject(0,'forced_turns',add_scalar,'arithmetic in direct turn statement')

    def test_smaller_walks(self):
        for name,extra,why in [('visit_counts','Whole','count walk depends on signed counts'),
                               ('walk_whole','Gaussian','simpler walk depends on lattice')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(replay.NS+extra),why)

    def test_pure_motion_tests(self):
        for name,extra in [('Advance','Whole'),('MotionTest','Divides')]:
            with self.subTest(name=name):
                self.reject(0,name,lambda r:r[3].append(replay.NS+extra),
                            'unexpected motion dependencies for '+name)

    def test_no_supplied_division_or_reduction(self):
        for name in ['prime_product_iff','prime_point_iff','node_iff_clear','euclidean_generator',
                     'number_layers','walk_euclidean']:
            with self.subTest(name=name):
                self.reject(1,name,lambda r:r[1].append(['h',True,replay.NS+'CommonGenerator',[]]),
                            'unexpected premises for '+name)

    def test_no_stored_datum(self):
        self.reject(0,'NativeLaws',lambda r:r[3].append('Concise.ContactInput.datum'),
                    'assumed solution in arithmetic')

    def test_supplied_prime(self):
        self.reject(1,'first_prime_node',lambda r:r[1].append(['h',True,replay.NS+'Atom',[]]),
                    'unexpected premises for first_prime_node')

    def test_axiom(self):
        self.reject(0,'phase_lattice',lambda r:r.__setitem__(1,'axiom'),
                    'uncertified declaration kind')

    def test_missing_theorem(self):
        data=copy.deepcopy(self.ledger)
        data[1].pop()
        with self.assertRaisesRegex(ValueError,'incomplete recording'):
            replay.analyze(data,self.prior,native=True)

    def test_signed_proposition(self):
        data=copy.deepcopy(self.ledger)
        row=next(r for r in data[1] if r[0]==replay.ALIAS+'hs_member_write')
        row[1][0][1]=not row[1][0][1]
        with self.assertRaisesRegex(ValueError,'changed signed theorem analysis'):
            replay.analyze(data,self.prior,native=True)


class GramProjectorTest(unittest.TestCase):
    """Direct matrix checks on rational representatives of both signed forms."""

    points=((1,0,0),(1,2,1),(1,1,-1),(1,-1,-1),(2,1,0),(1,-2,0),(1,2,0))

    @staticmethod
    def matrix(entry):
        return tuple(tuple(entry(i,j) for j in range(3)) for i in range(3))

    def mul(self,a,b):
        return self.matrix(lambda i,j:sum(a[i][k]*b[k][j] for k in range(3)))

    @staticmethod
    def trace(a):
        return sum(a[i][i] for i in range(3))

    @staticmethod
    def det(matrix):
        (a,b,c),(d,e,f),(g,h,i)=matrix
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

    @staticmethod
    def pair(sign,u,v):
        return u[0]*v[0]+sign*(u[1]*v[1]+u[2]*v[2])

    def projector(self,sign,u):
        d=self.pair(sign,u,u)
        return self.matrix(lambda i,j:Fraction(u[i]*u[j]*(1,sign,sign)[j],d))

    def packet(self,sign,pts):
        raw=self.matrix(lambda i,j:self.pair(sign,pts[i],pts[j]))
        h=self.matrix(lambda i,j:Fraction(raw[i][j],raw[i][i]))
        eta=tuple(h[i][j]*h[j][i] for i,j in ((0,1),(1,2),(2,0)))
        phase=h[0][1]*h[1][2]*h[2][0]
        return raw,h,eta,phase

    def test_oblique_norm_probe(self):
        for a,b in product(self.points,repeat=2):
            h=self.pair(1,a,b)
            if not h:
                continue
            r=self.matrix(lambda i,j:Fraction(a[i]*b[j],h))
            adj=self.matrix(lambda i,j:r[j][i])
            skew=self.matrix(lambda i,j:r[i][j]-adj[i][j])
            image=tuple(sum(x*y for x,y in zip(row,b)) for row in r)
            delta=tuple(x-y for x,y in zip(image,b))
            t=self.trace(self.mul(adj,r))
            self.assertEqual(self.mul(r,r),r)
            self.assertEqual(self.trace(r),1)
            self.assertEqual(self.pair(1,image,image),self.pair(1,b,b)+self.pair(1,delta,delta))
            self.assertEqual(self.pair(1,image,image),t*self.pair(1,b,b))
            self.assertEqual(self.trace(self.mul(skew,skew)),2-2*t)
            self.assertEqual(r==adj,t<=1)

    def test_finite_packet_walks_and_minors(self):
        for size in range(6):
            labels=range(size)
            for sign in (-1,1):
                def matrix(entry):
                    return tuple(tuple(entry(i,j) for j in labels) for i in labels)
                n=matrix(lambda i,j:Fraction((i+2)*(j-1)+sign*(i==j),i+1))
                power=n
                trace=sum(n[i][i] for i in labels)
                minors=sum(n[i][i]*n[j][j]-n[i][j]*n[j][i] for i in labels for j in range(i))
                for length in range(1,6):
                    walks=0
                    for route in product(labels,repeat=length):
                        weight=1
                        for i,j in zip(route,route[1:]+route[:1]):
                            weight*=n[i][j]
                        walks+=weight
                    self.assertEqual(walks,sum(power[i][i] for i in labels))
                    if length==2:
                        self.assertEqual(trace**2,walks+2*minors)
                    power=matrix(lambda i,j:sum(power[i][k]*n[k][j] for k in labels))

    def test_signed_gram_and_cycles(self):
        for sign in (-1,1):
            seen=set()
            for pts in combinations_with_replacement(self.points,3):
                raw,h,eta,phase=self.packet(sign,pts)
                volume=self.det(h)
                self.assertEqual(self.det(raw),volume*raw[0][0]*raw[1][1]*raw[2][2])
                self.assertEqual(volume,1-sum(eta)+2*phase)
                for arg in (-1,0,Fraction(1,3),1,2):
                    shifted=self.matrix(lambda i,j:arg*(i==j)-h[i][j])
                    t=arg-1
                    self.assertEqual(self.det(shifted),t**3-t*sum(eta)-2*phase)
                p,q,r=(self.projector(sign,u) for u in pts)
                word=self.mul(r,self.mul(q,p))
                self.assertEqual(self.trace(word),phase)
                self.assertEqual(self.trace(self.mul(word,word)),phase**2)
                seen.add((phase==0,volume==0))
            self.assertIn((True,False),seen)
            self.assertIn((False,True),seen)

    def test_compact_phase_witness(self):
        a,b,c,d=self.points[:4]
        for z,side in ((c,1),(d,-1)):
            raw,h,eta,phase=self.packet(1,(a,b,z))
            self.assertEqual(raw,((1,1,1),(1,6,2*side),(1,2*side,3)))
            self.assertEqual(eta,(Fraction(1,6),Fraction(2,9),Fraction(1,3)))
            self.assertEqual(phase,Fraction(side,9))
            self.assertEqual(self.det(h),Fraction(1,2) if side==1 else Fraction(1,18))

    def test_projectors_and_commutator(self):
        third=Fraction(1,3)
        def center(p):
            return self.matrix(lambda i,j:p[i][j]-third*(i==j))
        for sign in (-1,1):
            for u,v in product(self.points,repeat=2):
                p,q=self.projector(sign,u),self.projector(sign,v)
                uu,vv,uv=(self.pair(sign,x,y) for x,y in ((u,u),(v,v),(u,v)))
                image=tuple(sum(row[j]*v[j] for j in range(3)) for row in p)
                self.assertEqual(image,tuple(Fraction(x*uv,uu) for x in u))
                self.assertEqual(p,self.projector(sign,tuple(-3*x for x in u)))
                self.assertEqual(self.mul(p,p),p)
                self.assertEqual((self.trace(p),self.trace(center(p))),(1,0))
                eta=Fraction(uv**2,uu*vv)
                pq,qp=self.mul(p,q),self.mul(q,p)
                self.assertEqual(self.trace(pq),eta)
                self.assertEqual(self.trace(self.mul(center(p),center(q))),eta-third)
                bracket=self.matrix(lambda i,j:pq[i][j]-qp[i][j])
                square=self.trace(self.mul(bracket,bracket))
                self.assertEqual(square,2*eta*(eta-1))
                if uu>0 and vv>0:
                    self.assertGreaterEqual(-sign*square/2,0)


if __name__=='__main__':
    unittest.main()
