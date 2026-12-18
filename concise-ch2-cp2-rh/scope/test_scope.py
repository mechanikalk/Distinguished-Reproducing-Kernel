"""Consistency and corruption tests for the historical comparison and projection lookup."""
import unittest
from copy import deepcopy

from check import ROOT, current, history, inventory, table
from read import describe_item, describe_premise, lookup, records, route


class ScopeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = history()
        cls.now = current(ROOT/'verification')
        cls.names = records(ROOT/'verification')
        cls.outputs = inventory(cls.old,cls.now)

    def test_all_named_claims_including_unmapped(self):
        claims=table(self.outputs['claims.tsv'])
        source={r['key'] for r in self.old['source-items'] if r['category']=='assertion'}
        self.assertEqual(len(claims),198)
        self.assertEqual({r['key'] for r in claims},source)
        self.assertEqual(sum(r['internal_comparisons']=='0' for r in claims),67)
        compared=table(self.outputs['internal.tsv'])
        for r in claims:
            names=[p['theorem'] for p in compared if p['key']==r['key']]
            self.assertEqual(int(r['internal_comparisons']),len(names))
            self.assertEqual(r['theorem_names'],' '.join(sorted(names)) or '-')
            self.assertLessEqual(int(r['no_remaining_outer_arguments']),
                                 int(r['no_remaining_outer_propositions']))
            self.assertLessEqual(int(r['no_remaining_outer_propositions']),len(names))
            self.assertEqual(int(r['historical_conditions']),sum(int(r[k]) for k in
                ('inherited','explicit','retained_assumptions','retained_external_inputs',
                 'source_definition_dependencies')))
            self.assertEqual(r['exact_source_status'],'not-assessed')

    def test_premise_head_coverage(self):
        rows=table(self.outputs['premises.tsv'])
        _,proofs,applied,_=self.now
        self.assertEqual(len(rows),len({r['head'] for r in rows}))
        self.assertEqual(sum(int(r['occurrences']) for r in rows),
                         sum(p for args in proofs.values() for _,p,_,_ in args))
        self.assertEqual(sum(int(r['supplied']) for r in rows),
                         sum(len(used) for _,used,_ in applied.values()))
        for r in rows:
            self.assertEqual(int(r['occurrences']),int(r['supplied'])+int(r['remaining']))
            self.assertLessEqual(int(r['theorems_with_remaining_inputs']),int(r['theorem_count']))
        datum=next(r for r in rows if r['head']=='Concise.ContactInput.datum')
        self.assertEqual(datum['remaining'],'0')
        self.assertIn('supplied  RH.ricci_from_datum  3.h',
                      describe_premise(self.now,'Concise.ContactInput.datum'))
        self.assertIn('remaining  RH.connection_secant',describe_premise(self.now,'CurvatureStep'))

    def test_premise_report_rejects_bad_indices(self):
        kinds,proofs,applied,sha=self.now
        name=next(n for n in applied if n.endswith('.RH.curvature_from_datum'))
        for fixed in ([-1],[0,0],[len(proofs[name])]):
            modified=dict(applied)
            modified[name]=[fixed,[],[]]
            with self.assertRaisesRegex(ValueError,'invalid applied positions'):
                describe_premise((kinds,proofs,modified,sha),'CurvatureStep')

    def test_item_domains_and_earlier_references(self):
        report = describe_item(self.outputs,'303')
        self.assertEqual(report,describe_item(self.outputs,'FPL:prop:return'))
        self.assertIn('component  Concise.Geometry.exact_return',report)
        self.assertIn('RH.section_pull  [finite section span]',report)
        self.assertIn('External correspondence  not established',report)
        self.assertNotIn('RH.history_pull',report)
        other = describe_item(self.outputs,'331')
        self.assertIn('The pairing is held fixed',other)
        self.assertIn('RH.raw_scale  [two-face scale test only]',other)
        self.assertIn('Remaining  ka:other',other)

    def test_item_without_internal_results(self):
        self.assertIn('Current internal comparisons (0)',describe_item(self.outputs,'1'))
        with self.assertRaisesRegex(ValueError,'expected one manuscript'):
            describe_item(self.outputs,'3030')
        damaged = dict(self.outputs)
        damaged['conditions.tsv'] = damaged['conditions.tsv'].replace('FPL:unnumbered:normalization-rigidity','wrong')
        with self.assertRaisesRegex(ValueError,'inconsistent item join'):
            describe_item(damaged,'331')

    def test_paths_recover_every_leaf(self):
        for i,(name,(entry,_,_)) in enumerate(self.names.items()):
            bits = entry['path_from_root']
            self.assertEqual(route(bits,len(self.names)),i)
            if i % 241 == 0:
                self.assertEqual(lookup(self.names,'@'+bits),name)

    def test_reject_bad_paths(self):
        for path in ['', '0', '0100', 's', '111']:
            with self.assertRaises(ValueError):
                route(path,5)
        self.assertEqual(route('1',5),4)

    def test_qualified_and_ambiguous_names(self):
        self.assertTrue(lookup(self.names,'RH.frame_chart').endswith('.RH.frame_chart'))
        with self.assertRaises(ValueError):
            lookup(self.names,'not_a_theorem_in_this_index')
        with self.assertRaises(ValueError):
            lookup({'first.name':0,'second.name':1},'name')

    def test_distinguish_actual_and_suggested(self):
        hist = table(self.outputs['historical.tsv'])
        row = next(x for x in hist if x['name']=='Concise.QuadranceSpread.quadrance_add_spread')
        self.assertEqual(row['current_kind'],'absent')
        self.assertIn('hs_laws',row['current_candidate_keys'].split())
        self.assertEqual(row['open_comparison'],'True')
        for row in hist:
            if row['current_kind']=='theorem':
                self.assertIn(row['name'],self.names)

    def test_preserve_prior_status(self):
        new = table(self.outputs['historical.tsv'])
        for old,now in zip(self.old['history-coverage'],new,strict=True):
            self.assertTrue(old.items()<=now.items())

    def test_equality_index_preserves_literal_goals(self):
        rows = table(self.outputs['equalities.tsv'])
        self.assertEqual(len(rows),33)
        self.assertEqual(sum(int(r['prior_iff_proved']) for r in rows),151)
        self.assertEqual([r['group'] for r in rows if int(r['prior_iff_pending'])],['raw23','raw36'])
        self.assertTrue(all(r['literal_equality']=='open' for r in rows))
        source = {r['name']:r['historical_statement'] for r in self.old['source-statements']}
        names = [n for r in rows for n in r['names'].split()]
        self.assertEqual(len(set(names)),153)
        for r in rows:
            self.assertEqual(len(r['names'].split()),int(r['occurrences']))
            for n in r['names'].split():
                self.assertEqual(source[n].partition(' : ')[2],r['historical_type'])

    def test_reject_missing_historical_statement(self):
        data = dict(self.old)
        data['source-statements'] = self.old['source-statements'][:-1]
        with self.assertRaisesRegex(ValueError,'historical statement coverage'):
            inventory(data,self.now)

    def test_reject_changed_type_in_group(self):
        data = deepcopy(self.old)
        name = table(self.outputs['equalities.tsv'])[0]['names'].split()[0]
        row = next(r for r in data['source-statements'] if r['name']==name)
        row['historical_statement'] += ' → False'
        with self.assertRaisesRegex(ValueError,'inconsistent printed type'):
            inventory(data,self.now)

    def test_internal_geometry_keeps_the_domain(self):
        rows = table(self.outputs['internal.tsv'])
        keys=(2,5,6,9,10,11,12,13,14,15,23,24,25,26,27,28,29,31,32,35,36,37,38,39,40,41,42,
              43,44,45,46,47,48,63,73,74,75,76,78,79,80,81,82,84,85,86,87,88,89,90,94,98,99,
              101,102,103,104,105,106,108,110,111,112,
              113,114,115,116,118,121,122,123,126,128,129,130,132,133,134,135,136,137,138,139,
              140,142,143,144,145,146,147,148,149,150,151,152,153,159,160,161,162,163,164,
              165,166,167,168,169,176,177,179,180,181,182,183,184,185,186,187,188,190,194,
              202,203,204,206,207,208,209,211,212,213,214,
              215,216,218,219,221,222,224,225,226,228,233,234,235,237,238,239,240,242,243,247,249,250,
              251,252,253,259,260,268,269,270,271,273,274,275,276,277,283,285,290,291,295,296,303,304,314,315,
              316,331,332,371,403,425,426,446,447,451,452,453,454,467,468,469,470,473,474,475,
              477,478,479,480,481,483,484,494,
              495,500,505,506,507,508,509,510,511,516,517,518,519,539,546,555,556,557,558,559,
              561,562,563,564,565,567,568,569,570,571,572,
              575,576,577,579,581,584,591,604,612,615,616,617,619,621,622,632,636,638,643,666,669,672,674,
              676,681,688,691)
        self.assertEqual({r['key'] for r in rows},{str(k) for k in keys})
        self.assertEqual(len(rows),665)
        self.assertEqual(len({(r['key'],r['theorem']) for r in rows}),len(rows))
        no_props={'tower_bases','response_iff','metric_domain','response_det','radial_density',
                  'chart_laws','chart_faces','curvature_tensor','curvature_laws','ricci_contract',
                  'scalar_regular','curvature_weight','ricci_area','event_faces','value_laws',
                  'frame_laws','shell_compact_range','shell_ball_range','shell_limit','hs_same_group',
                  'lift_table_iff','signed_orbit','origin_test','automorphy_laws','shell_unit',
                  'ball_range','hs_anisotropic','affine_multiple','triangle_cycle','cycle_pair','reversal_laws',
                  'gram_read','hp_wrong_slot','det_volume','complement_laws','pencil_turn',
                  'gram_loop_cycle','phase_witness','phase_example','phase_cubic','phase_disjoint','center_laws',
                  'sixth_pair','band_central_total','band_sum_laws','grid_size_laws','band_cell_iff','band_label_total'}
        no_frame={'triangle_cycle','side_motion','side_line_motion','bisector_motion','preserved_read',
                  'word_over','chart_word','word_projection','index_routes','section_column','section_scale','section_add','section_pull',
                  'section_return','band_cell_iff'}
        for row in rows:
            self.assertIn(row['theorem'],self.now[1])
            self.assertEqual(row['external_correspondence'],'not established')
            name=row['theorem'].split('.')[-1]
            self.assertEqual(row['domain']=='-',name in no_props,name)
            self.assertEqual(row['supplied']=='-',name in no_frame,name)
        self.assertEqual([r['domain'] for r in rows if r['key']=='121'],['ra:Aligned rb:Aligned ny:Not'])

    def test_chart_domains(self):
        rows=table(self.outputs['internal.tsv'])
        t={r['theorem'].split('.')[-1]:r for r in rows}
        self.assertEqual(t['signed_base']['domain'],'dxy:hs_pair p:SignedProbe')
        self.assertEqual(t['chart_step']['domain'],'base:hs_pair nd:Not xu:IntrinsicSum next:hs_pair nn:Not')
        self.assertIn('h:FirstResponse',t['response_remainder']['domain'])
        self.assertIn('h:ChartMetric',t['metric_tensor']['domain'])
        self.assertIn('linear:forall',t['area_all']['domain'])
        self.assertEqual(t['metric_det']['domain'],'base:hs_pair dc:hs_cube')
        self.assertEqual(t['metric_density']['domain'],'base:hs_pair pd:ro_positive')
        self.assertEqual({r['key'] for r in rows if r['theorem'].endswith('.radial_density')},{'15','371'})
        self.assertEqual(t['radial_density']['supplied'],"w:rw_marked pin:DistinctAxis k':forall l':forall")

    def test_curvature_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['tangent_total']['domain'],'base:hs_pair nd:Not')
        self.assertEqual(t['positive_chart_iff']['domain'],'base:hs_pair')
        self.assertEqual(t['chart_faces']['domain'],'-')
        self.assertEqual(t['curvature_total']['domain'],t['tangent_total']['domain'])
        self.assertEqual(t['tensor_total']['domain'],t['tangent_total']['domain'])
        self.assertEqual(t['tensor_unique']['domain'],'h:CurvatureTensor g:CurvatureTensor')
        self.assertEqual(t['curvature_operator']['domain'],
                         'gu:FirstResponse gv:FirstResponse jp:SignedProbe jq:SignedProbe')
        self.assertEqual(t['curvature_tensor']['domain'],'-')
        self.assertEqual(t['curvature_laws']['supplied'],'w:rw_marked pin:DistinctAxis')
        self.assertEqual(t['tensor_bisection']['domain'],'hu:TangentPair hv:TangentPair vu:TangentPair')
        self.assertEqual(t['tensor_section']['domain'],
                         'base:hs_pair pd:ro_positive nu:Not hu:TangentPair sq:am_mul two:IntrinsicSum')
        self.assertEqual(t['ricci_tensor']['domain'],'h:TangentPair aa:IntrinsicSum ba:IntrinsicSum')
        self.assertEqual(t['scalar_tensor']['domain'],
                         'base:hs_pair nd:Not two:IntrinsicSum three:IntrinsicSum six:IntrinsicSum')
        self.assertEqual(t['scalar_face']['domain'],'h:ScalarTensor g:ScalarTensor')

    def test_coefficient_convention_and_repeated_displays(self):
        rows=table(self.outputs['internal.tsv'])
        repeated={r['key'] for r in rows if r['source_kind']=='unnumbered' and r['item_id'].startswith('CDI:')}
        self.assertEqual(repeated,{'403','425','426','446','447','451','452','453','454','467','468',
                                   '469','470','473','474','475','477','478',
                                   '479','480','481','483','484','494','495','500','505','506','507','508',
                                   '509','510','511','516','517','518','519','539','546','555','556',
                                   '557','558','559','561','562','563','564','565','567','568','569',
                                   '570','571','572','575','576','577','579','581','584','591','604','612',
                                   '615','616','617','619','621','622','632','636','638','643','666','669','672',
                                   '674','676','681','688','691'})
        by_name={r['theorem'].split('.')[-1]:r for r in rows}
        self.assertIn('change:BackVariation',by_name['variation_remainder']['domain'])
        self.assertIn('change:CurvatureStep',by_name['connection_secant']['domain'])
        self.assertEqual(by_name['connection_secant']['domain'].count(':ConnectionRead'),2)
        for name,keys in [('curvature_tensor',{'10','425','494','591'}),
                          ('tensor_section',{'11','495'}),('ricci_tensor',{'12','426','495'}),
                          ('scalar_tensor',{'12','495'}),('scalar_face',{'604','688'})]:
            self.assertEqual({r['key'] for r in rows if r['theorem'].endswith('.'+name)},keys)
        self.assertFalse({'369','370'} & {r['key'] for r in rows})

    def test_reject_incomplete_geometry_applications(self):
        kinds,proofs,applied,sha=self.now
        for name in ('ricci_from_datum','curvature_laws','curvature_from_datum','curvature_closure',
                     'transport_laws','automorphy_laws','automorphy_shared','automorphy_from_datum',
                     'grid_laws','tensor_laws','grid_size_laws','band_sum_laws','band_laws','band_from_datum',
                     'gram_laws','gram_from_datum','center_laws','projector_laws','projector_from_datum'):
            n=next(n for n in proofs if n.endswith('.RH.'+name))
            changed=dict(applied)
            changed[n]=[applied[n][0][:-1],*applied[n][1:]]
            with self.assertRaisesRegex(ValueError,'unverified projection package '+name):
                inventory(self.old,(kinds,proofs,changed,sha))
        for name in ('curvature_model','automorphy_model','gram_model','projector_model','band_model'):
            model=next(n for n in proofs if n.endswith('.RH.'+name))
            changed=dict(proofs)
            changed[model]=[['extra',True,'other',[]]]
            with self.assertRaisesRegex(ValueError,'unverified projection package '+name):
                inventory(self.old,(kinds,changed,applied,sha))

    def test_projective_stabilizer_and_chart_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['unit_lift']['domain'],'act:TableAction')
        self.assertEqual(t['full_fixes_origin']['domain'],'law:hs_preserves all:hs_defined full:forall')
        self.assertEqual(t['fixed_phase']['domain'],'law:hs_preserves all:hs_defined hit:ChartLift')
        self.assertEqual(t['chart_action_iff']['domain'],'law:hs_preserves all:hs_defined')
        self.assertEqual(t['dual_stabilizer']['domain'],t['chart_action_iff']['domain'])
        self.assertEqual(t['origin_unit']['domain'],t['chart_action_iff']['domain'])
        self.assertEqual(t['origin_test']['domain'],'-')
        self.assertEqual(t['moving_pole']['domain'],'law:hs_preserves all:hs_defined h:ChartPart nx:Not')
        self.assertEqual(t['lift_table_iff']['domain'],'-')
        self.assertEqual(t['lift_table_iff']['supplied'],"w:rw_marked k':forall l':forall")
        self.assertEqual(t['signed_orbit']['domain'],'-')
        self.assertEqual(t['moving_swap']['domain'],'base:hs_pair pd:ro_positive')
        self.assertEqual(t['lift_iff']['domain'],'law:hs_preserves all:hs_defined h:other')
        self.assertEqual(t['ball_lift_total']['domain'],'law:hs_preserves all:hs_defined bx:rball')
        self.assertEqual(t['lift_cocycle_iff']['domain'],
                         'law:hs_preserves all:hs_defined other:hs_preserves full:hs_defined '
                         'first:ChartLift second:ChartLift')
        # A characterization with no proposition premises still ranges over
        # a sign and a test relation. A given homogeneous motion stays free.
        _,proofs,applied,_=self.now
        for short,expected in [('lift_table_iff',{'sign','T'}),('chart_action_iff',{'sign','R'}),
                               ('signed_orbit',{'x','y'}),('origin_test',{'R'})]:
            name=t[short]['theorem']
            fixed=applied[name][0]
            self.assertEqual({v for i,(v,p,_,_) in enumerate(proofs[name]) if not p and i not in fixed},expected)

    def test_automorphy_graph_and_weights(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['preserved_read']['supplied'],'-')
        self.assertEqual(t['preserved_read']['domain'],'law:hs_preserves au:other bv:other')
        for short in ('automorphy_read','automorphy_domain','automorphy_substitution'):
            self.assertEqual(t[short]['domain'],t['preserved_read']['domain']+
                             ' ni:Not nj:Not one:hs_smul two:hs_smul')
        self.assertEqual(t['automorphy_substitution']['convention'],'quadrance substitution only')
        _,proofs,applied,_=self.now
        n=t['automorphy_substitution']['theorem']
        free={v for i,(v,p,_,_) in enumerate(proofs[n]) if not p and i not in applied[n][0]}
        self.assertTrue({'G','z','R'} <= free)
        self.assertEqual(t['compact_cubic']['domain'],'h:EndpointWeights')
        self.assertEqual(t['partner_cubic']['domain'],"bx:rball by':rball bu:rball bv:rball h:EndpointWeights")
        self.assertEqual(t['chart_entry']['domain'],'law:hs_preserves one:ChartLift two:ChartLift')
        self.assertEqual(t['chart_compact']['domain'],t['chart_entry']['domain'])
        self.assertEqual(t['chart_partner']['domain'],t['chart_entry']['domain']+" bx:rball by':rball")
        self.assertEqual(t['chart_compact']['supplied'],"w:rw_marked pin:DistinctAxis k':forall")
        self.assertEqual(t['chart_partner']['supplied'],"w:rw_marked pin:DistinctAxis l':forall")
        self.assertEqual(t['endpoint_weights']['domain'],
                         'ri:Aligned ni:Not rj:Aligned nj:Not atx:CarriesEntry aty:CarriesEntry move:CarriesEntry')
        self.assertEqual(t['automorphy_compact']['domain'],'path:EdgeWord scale:forall agree:forall ck:rc_count')
        self.assertEqual(t['automorphy_partner']['domain'],
                         "path:EdgeWord scale:forall agree:forall ball:forall ball':forall ck:rc_count")
        self.assertEqual(t['automorphy_cycle']['domain'],'path:EdgeWord scale:forall agree:forall')
        self.assertEqual(t['chart_cycle']['domain'],'law:hs_preserves path:EdgeWord move:forall')
        self.assertEqual(t['chart_plus_word']['domain'],t['chart_cycle']['domain']+' ck:rc_count')
        self.assertEqual(t['chart_minus_word']['domain'],t['chart_cycle']['domain']+' ball:forall ck:rc_count')
        self.assertEqual(t['word_over']['domain'],'path:EdgeWord onto:forall pa:Eq pb:Eq')
        self.assertEqual(t['chart_word']['domain'],'path:EdgeWord move:forall')
        self.assertEqual(t['chart_kernel_word']['domain'],t['chart_word']['domain'])
        self.assertEqual(t['chart_kernel_word']['supplied'],"w:rw_marked pin:DistinctAxis k':forall l':forall")
        self.assertEqual(t['chart_cross']['domain'],
                         'law:hs_preserves one:ChartPart two:ChartPart three:ChartPart four:ChartPart')
        self.assertEqual(t['automorphy_laws']['supplied'],t['chart_kernel_word']['supplied'])
        self.assertEqual(t['automorphy_gram']['domain'],'rb:forall scale:forall agree:forall')
        self.assertEqual(t['automorphy_normalized']['domain'],
                         'path:EdgeWord ra:forall rb:forall pa:forall pb:forall scale:forall agree:forall')

    def test_repeated_automorphy_comparisons(self):
        rows=table(self.outputs['internal.tsv'])
        for name,keys in [('lift_table_iff',{'2','539','669'}), ('unit_lift',{'2','316'}),
                          ('dual_stabilizer',{'2','539','669'}),
                          ('chart_entry',{'43','447','509'}),
                          ('chart_compact',{'45','46','315','500','510','511','612','691'}),
                          ('chart_partner',{'45','46','315','500','510','511','612','691'}),
                          ('lift_cocycle_iff',{'43','508'}), ('automorphy_substitution',{'63','616'}),
                          ('chart_cycle',{'48','612','666','691'}),
                          ('chart_cross',{'48','612','621','666','691'}),
                          ('chart_kernel_word',{'48','666','691'})]:
            uses=[r for r in rows if r['theorem'].endswith('.'+name)]
            self.assertEqual({r['key'] for r in uses},keys)
            self.assertEqual(len({(r['supplied'],r['domain']) for r in uses}),1)
        self.assertIn('RH.automorphy_substitution  [quadrance substitution only]',describe_item(self.outputs,'63'))
        self.assertFalse({'449','450','514','515'} & {r['key'] for r in rows})

    def test_weight_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['weight_normal']['domain'],'single:forall h:Amplitude ck:rc_count')
        self.assertEqual(t['weight_word']['domain'],'single:forall path:EdgeWord ck:rc_count old:other')
        self.assertEqual(t['weight_amplitude_add']['domain'].count(':rc_count'),2)
        self.assertEqual(t['determinant_exponent']['domain'],'two:IntrinsicSum three:IntrinsicSum')
        self.assertEqual(t['column_power']['domain'],'two:IntrinsicSum three:IntrinsicSum base:hs_pair')
        self.assertEqual(t['weight_faces']['domain'],t['determinant_exponent']['domain'])
        self.assertEqual(t['tower_laws']['domain'],'single:forall')
        self.assertEqual(t['chart_laws']['supplied'],"w:rw_marked pin:DistinctAxis k':forall l':forall")

    def test_reject_missing_chart_or_height_application(self):
        kinds,proofs,applied,sha=self.now
        for name in ('area_from_datum','height_presentation_closure','chart_return_from_datum'):
            n=next(n for n in proofs if n.endswith('.RH.'+name))
            changed=dict(applied)
            del changed[n]
            with self.assertRaisesRegex(ValueError,'unverified projection package '+name):
                inventory(self.old,(kinds,proofs,changed,sha))

    def test_shell_domains(self):
        rows={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(rows['shell_radius']['domain'],'xx:ap_value')
        self.assertEqual(rows['shell_sum']['domain'],'plus:hs_pair minus:hs_pair two:IntrinsicSum')
        self.assertEqual(rows['shell_scale']['domain'],
                         "plus:hs_pair minus:hs_pair plus':hs_pair minus':hs_pair cp:am_mul cm:am_mul")
        self.assertEqual(rows['shell_squeeze']['domain'],
                         'xx:ap_value minus:hs_pair bx:rball na:ro_real_square aa:am_mul')
        self.assertEqual(rows['shell_tolerance']['domain'],'pa:ro_positive')
        self.assertEqual(rows['shell_limit']['supplied'],'w:rw_marked pin:DistinctAxis')
        self.assertEqual(rows['an_fixed']['domain'],'xy:IntrinsicSum')
        self.assertEqual(rows['shell_fixed']['domain'],'plus:hs_pair minus:hs_pair')
        self.assertEqual(rows['hs_reverse_sign']['domain'],'h:hs_sign')

    def test_stabilizer_domains(self):
        rows={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertTrue(rows['hs_same_group']['theorem'].endswith('.Joint.hs_same_group'))
        self.assertEqual(rows['hs_same_group']['supplied'],'sol:rax_solution')
        self.assertEqual(rows['frame_complete']['domain'],'xx:ap_value live:Not')
        self.assertEqual(rows['frame_action']['domain'],'s:PlaneFrame t:PlaneFrame')
        self.assertEqual(rows['shell_orbit']['domain'],'xx:ap_value')
        self.assertEqual(rows['frame_origin']['domain'],'a:TableAction z:SameRow')
        self.assertEqual(rows['fix_classify']['domain'],'s:PlaneFrame r:TableAction fix:other')
        self.assertEqual(rows['fix_realize']['domain'],'s:PlaneFrame unit:NormAt')
        self.assertEqual(rows['fix_compose']['domain'],'r:FixLabel s:FixLabel ab:am_mul')

    def test_radial_contrasts_keep_analytic_scope(self):
        rows=table(self.outputs['internal.tsv'])
        self.assertEqual({r['key'] for r in rows if r['convention']=='algebraic inputs only'},
                         {'276','277'})
        self.assertTrue(all(r['convention']=='algebraic inputs only'
                            for r in rows if r['key'] in ('276','277')))
        self.assertEqual([r['theorem'].split('.')[-1] for r in rows if r['key']=='277'],
                         ['shell_unit'])

    def test_state_return_domains(self):
        rows=[r for r in table(self.outputs['internal.tsv']) if r['item_id'].startswith('FPL:')]
        self.assertEqual({r['key'] for r in rows},{'303','304','314','315','316','331','332','371'})
        self.assertEqual({r['key'] for r in rows if r['convention']=='finite section span'},{'303','304'})
        t={r['theorem'].split('.')[-1]:r for r in rows}
        self.assertEqual(t['companion']['domain'],'uu:ap_value phase:NormAt')
        self.assertEqual(t['section_pull']['domain'],'act:TableAction dom:KeepsDomain f:SectionSpan')
        self.assertEqual(t['history_pull']['domain'],
            'same:forall dom:KeepsDomain path:JointPower s:CarriedFrame r:FrameTurn valid:forall')
        self.assertEqual(t['event_cycle']['domain'],t['history_four']['domain'])
        self.assertEqual(t['event_faces']['supplied'],'sol:rax_solution')
        self.assertEqual(t['frame_laws']['domain'],'-')
        self.assertTrue(all(r['external_correspondence']=='not established' for r in rows))

    def test_scale_and_hamiltonian_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['raw_scale']['convention'],'two-face scale test only')
        self.assertEqual(t['raw_scale']['domain'],'ka:other lb:other kp:other lq:other ca:am_mul cb:am_mul')
        self.assertEqual(t['frame_skew']['domain'],'s:CarriedFrame r:FrameTurn xp:other yq:other py:ap_value xq:ap_value')
        self.assertEqual(t['frame_hamiltonian']['domain'],'s:CarriedFrame r:FrameTurn')
        self.assertIn('hi:Turn',t['frame_hamiltonian']['supplied'])

    def test_bound_domains(self):
        rows={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(rows['compact_overlap']['domain'],'read:hs_read')
        self.assertEqual(rows['partner_overlap']['domain'],"bx:rball by':rball read:hs_read")
        self.assertEqual(rows['compact_packet']['domain'],'aa:NormAt')
        self.assertEqual(rows['ball_range']['domain'],'-')
        self.assertEqual(rows['ball_cauchy']['domain'].count(':rball'),1)
        self.assertIn('nj:Not',rows['form_cauchy']['domain'])
        self.assertTrue(rows['hs_anisotropic']['theorem'].endswith('.Joint.hs_anisotropic'))

    def test_cycle_domains(self):
        rows={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(rows['cycle_scale']['domain'],'path:EdgeWord change:forall')
        self.assertEqual(rows['compact_holonomy']['domain'],'path:EdgeWord h:CycleProduct')
        self.assertEqual(rows['partner_holonomy']['domain'],'path:EdgeWord ball:forall h:CycleProduct')
        self.assertEqual(rows['based_triangles']['domain'],'path:EdgeWord diag:forall spoke:forall h:CycleProduct')
        self.assertEqual(rows['triangle_cycle']['supplied'],'-')
        self.assertEqual(rows['cycle_reverse']['domain'].split()[1:],
                         rows['triangle_reverse']['domain'].split())

    def test_signed_triangle_and_cubic_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['gram_triangle_total']['domain'],'ra:Aligned rb:Aligned rc:Aligned na:Not nb:Not nc:Not')
        self.assertEqual(t['gram_normalized_at']['domain'],
                         'first:hp_gram_column second:hp_gram_column third:hp_gram_column uv:am_mul iw:am_mul det:hp_det')
        self.assertEqual(t['gram_triangle_identity']['domain'],'h:GramTriangle')
        self.assertEqual(t['gram_triangle_compare']['domain'],
                         'first:GramTriangle second:GramTriangle pa:SameRow pb:SameRow pc:SameRow '
                         "rs:am_star rs':am_star rk:IntrinsicSum rk':IntrinsicSum")
        change='ia:hs_smul jb:hs_smul kc:hs_smul ni:Not nj:Not nk:Not'
        self.assertEqual(t['gram_loop_gauge']['domain'],change)
        self.assertEqual(t['gram_triangle_gauge']['domain'],change)
        self.assertEqual(t['gram_cubic_gauge']['domain'],'tri:GramTriangle '+change+' rh:Aligned')
        self.assertEqual(t['centered_cubic']['domain'],
                         'det:CenteredDet xy:am_mul zt:am_mul vu:am_mul xz:am_mul iv:am_mul uy:am_mul jt:am_mul')
        self.assertEqual(t['gram_characteristic']['domain'],'tri:GramTriangle rs:am_star rh:Aligned')
        self.assertEqual(t['gram_packet_cubic']['domain'],'tri:GramTriangle rs:am_star rl:Aligned')
        self.assertEqual(t['gram_constant']['domain'],'vol:GramNormalized eh:IntrinsicSum')
        self.assertEqual(t['gram_unit_matrix']['domain'],'pa:Exists pb:Exists pc:Exists')
        self.assertEqual(t['gram_specialization']['domain'],'tri:GramTriangle '+t['gram_unit_matrix']['domain'])
        # The actual compact examples require no external choice of points.
        _,proofs,applied,_=self.now
        for short in ('phase_witness','phase_example','phase_cubic','phase_disjoint'):
            name=t[short]['theorem']
            self.assertEqual(applied[name][0],list(range(len(proofs[name]))))
        name=t['gram_loop_cycle']['theorem']
        self.assertEqual({v for i,(v,p,_,_) in enumerate(proofs[name]) if i not in applied[name][0]},
                         {'sign','A','B','C','r'})

    def test_projector_and_trace_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['projector_at']['domain'],'zz:hs_form az:hs_form')
        self.assertEqual(t['projector_descent']['domain'],'iz:hs_smul ni:Not')
        self.assertEqual(t['projector_adjoint']['domain'],'one:Projector two:Projector')
        self.assertEqual(t['projector_trace']['domain'],'zz:hs_form nd:Not')
        self.assertEqual(t['projector_trace']['supplied'],'w:rw_marked pin:DistinctAxis')
        self.assertEqual(t['center_laws']['supplied'],'w:rw_marked pin:DistinctAxis hi:Turn')
        self.assertEqual(t['center_unique']['domain'],'ee:IntrinsicSum ae:IntrinsicSum')
        self.assertEqual(t['center_test']['domain'],'zz:hs_form nd:Not rj:Aligned ee:IntrinsicSum ae:IntrinsicSum')
        self.assertEqual(t['centered_trace']['domain'],'zz:hs_form nd:Not ee:IntrinsicSum ae:IntrinsicSum jb:am_mul')
        self.assertEqual(t['turned_trace']['domain'],t['centered_trace']['domain']+' ri:Aligned')
        self.assertEqual(t['turned_skew']['supplied'],'w:rw_marked hi:Turn')
        self.assertEqual(t['turned_skew']['domain'],
                         'fixed:am_star one:TurnProjection two:TurnProjection bc:hs_form ae:hs_form')
        self.assertEqual(t['projector_pair_trace']['domain'],'pair:GramCross')
        self.assertEqual(t['centered_pair_trace']['domain'],'ee:IntrinsicSum ae:IntrinsicSum jb:am_mul pair:GramCross')
        self.assertEqual(t['word_projection']['domain'],'path:EdgeWord')
        self.assertEqual(t['projection_trace']['domain'],'ra:forall na:forall path:ProjectionProduct')
        self.assertEqual(t['projection_cycle']['domain'],t['projection_trace']['domain'])
        self.assertEqual(t['outgoing_gauge']['domain'],'path:EdgeWord change:forall')
        self.assertEqual(t['projection_product_gauge']['domain'],'change:forall path:ProjectionProduct')
        self.assertEqual(t['commutator_square']['domain'],'pair:GramCross sq:am_mul tr:CarrierTrace')
        self.assertEqual(t['bracket_spread']['domain'],'read:hs_read')
        for name in ('projector_covariance','centered_covariance','turned_covariance'):
            self.assertEqual(t[name]['domain'],'law:hs_preserves all:hs_defined zu:other av:other bw:other')

    def test_repeated_projector_and_cubic_comparisons(self):
        rows=table(self.outputs['internal.tsv'])
        for name,keys in [('gram_loop_cycle',{'73','80','505','507'}),
                          ('gram_triangle_identity',{'75','235','252','577','676'}),
                          ('projector_at',{'85','451','516'}),
                          ('centered_pair_trace',{'87','453','517'}),
                          ('projection_trace',{'88','452','518','619'}),
                          ('bracket_spread',{'90','454','519'}),
                          ('gram_characteristic',{'234','480','575'}),
                          ('gram_packet_cubic',{'235','237','481','576','643'})]:
            uses=[r for r in rows if r['theorem'].endswith('.'+name)]
            self.assertEqual({r['key'] for r in uses},keys)
            self.assertEqual(len({(r['supplied'],r['domain']) for r in uses}),1)
        self.assertFalse({'77','83','91','92','93','236','482','520'} & {r['key'] for r in rows})
        self.assertEqual([r['convention'] for r in rows if r['key']=='577'],['determinant only'])

    def test_reject_hidden_triangle_or_trace_condition(self):
        kinds,proofs,applied,sha=self.now
        for name in ('gram_specialization','projection_trace','centered_pair_trace','commutator_square'):
            n=next(n for n in proofs if n.endswith('.RH.'+name))
            changed=dict(applied)
            changed[n]=[list(range(len(proofs[n])))]
            with self.assertRaisesRegex(ValueError,'changed projection domain '+name):
                inventory(self.old,(kinds,proofs,changed,sha))

    def test_normalized_packet_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['triangle_phase']['domain'],
                         'ni:Not nj:Not nk:Not first:EntryScale second:EntryScale third:EntryScale '
                         'rc:Aligned ab:am_mul uc:am_mul rs:am_mul vt:am_mul')
        self.assertEqual(t['amplitude_product']['domain'],
                         'single:forall h:Amplitude hp:DiagonalRoot hq:DiagonalRoot pq:am_mul')
        self.assertEqual(t['amplitude_covariance']['domain'],
                         'atx:CarriesEntry aty:CarriesEntry move:CarriesEntry pi:EndpointPhase pj:EndpointPhase')
        self.assertEqual(t['normalized_cross']['domain'],'axis:forall single:forall pos:forall')
        self.assertEqual(t['normalized_phase']['domain'],'path:EdgeWord axis:forall single:forall pos:forall raw:other')
        self.assertEqual(t['normalized_word']['domain'],'path:EdgeWord axis:forall single:forall pos:forall h:other g:other')
        self.assertEqual(t['automorphy_ratio']['domain'],'path:EdgeWord axis:forall single:forall total:forall pos:forall')
        self.assertEqual(t['normalized_cross']['supplied'],'w:rw_marked pin:DistinctAxis')
        self.assertEqual(t['normalized_phase']['supplied'],t['normalized_cross']['supplied'])
        self.assertEqual(t['triangle_phase']['supplied'],t['normalized_cross']['supplied'])
        self.assertIn('RH.normalized_cross  [positive diagonal normalization]',describe_item(self.outputs,'291'))

    def test_residual_and_dual_packet_domains(self):
        t={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(t['residual_gram']['domain'],'ra:Aligned rb:Aligned ny:Not')
        self.assertEqual(t['hs_residual_gram']['domain'],
                         'xx:hs_pair yy:hs_pair nj:Not xy:hs_pair yx:hs_pair mn:am_mul ij:am_mul drop:hs_drop')
        self.assertEqual(t['hs_projective']['domain'],'nl:Not nm:Not la:am_mul lx:am_mul mb:am_mul my:am_mul')
        self.assertEqual(t['hp_adjugate']['domain'],
                         "hf:hp_axes hg:hp_axes hh:hp_axes hc:hp_axes gh:hp_wedge hf':hp_wedge "
                         'fg:hp_wedge hn:hp_dot cw:hp_mulVec dc:hp_smul')
        self.assertEqual(t['hp_line_basis']['domain'],
                         'left:hp_polar right:hp_polar g:hp_change h:hp_change ni:Not nj:Not '
                         'xu:hp_coords yv:hp_coords uw:hp_coords vc:hp_coords')
        self.assertEqual(t['pole_eval_iff']['domain'],'pol:hp_polar cz:hp_coords')
        self.assertEqual(t['polar_sides']['domain'],'ra:Aligned rb:Aligned rc:Aligned rd:Aligned')
        self.assertEqual(t['side_vertex']['domain'],'aa:hs_pair ab:hs_pair bb:hs_pair bc:hs_pair cc:hs_pair ac:hs_pair')
        self.assertEqual(t['triangle_norm']['domain'],'pa:Exists pb:Exists pc:Exists h:CycleTriangle')
        self.assertEqual(t['hp_gram_det']['domain'],
                         "ax:hp_coords by':hp_coords cz:hp_coords vol:hp_det dm:am_star "
                         'aa:hp_gram_column bb:hp_gram_column cc:hp_gram_column')

    def test_finite_action_and_trace_domains(self):
        rows=table(self.outputs['internal.tsv'])
        t={r['theorem'].split('.')[-1]:r for r in rows}
        self.assertEqual(t['index_row']['domain'],'sum:IndexSum entry:HermitianEntries ru:forall hi:other')
        self.assertEqual(t['index_pair_diag']['domain'],'sum:IndexSum h:IndexPair')
        self.assertEqual(t['index_trace_real']['domain'],'sum:IndexSum h:other herm:forall')
        self.assertEqual(t['hermitian_action']['domain'],
                         'sum:IndexSum entry:HermitianEntries ru:forall rv:forall au:IndexAction av:IndexAction')
        self.assertEqual(t['hermitian_eigen']['domain'],
                         'sum:IndexSum entry:HermitianEntries ru:forall nz:Exists au:IndexAction sm:forall')
        self.assertEqual(t['hermitian_orthogonal']['domain'],
                         t['hermitian_action']['domain']+' sm:forall sn:forall nv:Exists ne:Not')
        self.assertEqual(t['index_walk_trace']['domain'],'sum:IndexSum axis:forall power:IndexPower')
        self.assertEqual(t['index_walk_trace']['supplied'],'w:rw_marked pin:DistinctAxis')
        self.assertEqual(t['index_routes']['domain'],'power:IndexPower')
        self.assertEqual(t['index_normalized_trace']['domain'],
                         'sum:IndexSum axis:forall single:forall pos:forall power:IndexPower routes:WalkRoutes')
        self.assertEqual(t['index_newton_total']['domain'],'sum:IndexSum axis:forall')
        self.assertEqual(t['index_newton']['domain'],
                         'sum:IndexSum axis:forall tr:other sq:am_mul power:other pair:PairFold ss:IntrinsicSum')
        self.assertEqual(t['index_power_real']['domain'],
                         'sum:IndexSum total:forall herm:forall power:IndexPower trace:other')
        self.assertEqual(t['index_walk_real']['domain'],t['index_power_real']['domain'])
        self.assertEqual(t['index_power_total']['domain'],
                         'sum:IndexSum axis:forall total:forall power:IndexPower hi:other hj:other')
        self.assertEqual(t['index_power_single']['domain'],
                         'sum:IndexSum single:forall power:IndexPower hi:other hj:other one:other two:other')

    def test_packet_coverage_limits(self):
        rows=table(self.outputs['internal.tsv'])
        for name,keys in [('triangle_phase',{'78','202','253'}),
                          ('normalized_cross',{'291','681'}),
                          ('amplitude_covariance',{'204','477','569','636'}),
                          ('gram_normalized_at',{'74','207','570'}),
                          ('gram_specialization',{'207','240','252','253','479','570'}),
                          ('index_walk_trace',{'228','478','572'}),
                          ('index_routes',{'206','570'}),
                          ('index_normalized_trace',{'206','570'}),
                          ('index_newton',{'242','243','483','579'}),
                          ('index_newton_total',{'242','243','483','579'}),
                          ('polar_sides',{'133','219','221','222','224','584'}),
                          ('hp_gram_det',{'252','259','260'})]:
            uses=[r for r in rows if r['theorem'].endswith('.'+name)]
            self.assertEqual({r['key'] for r in uses},keys)
            self.assertEqual(len({(r['supplied'],r['domain']) for r in uses}),1)
        self.assertFalse({'200','201','220','229','236','254','255','302','305'} & {r['key'] for r in rows})
        self.assertEqual({r['convention'] for r in rows if r['key']=='252'},{'necessary conditions on triples'})

    def test_reject_hidden_packet_inputs(self):
        kinds,proofs,applied,sha=self.now
        for name in ('normalized_cross','triangle_phase','hp_line_basis','hermitian_eigen','index_walk_trace',
                     'index_normalized_trace','index_newton','index_newton_total'):
            n=next(n for n in proofs if n.endswith('.RH.'+name))
            changed=dict(applied)
            changed[n]=[list(range(len(proofs[n])))]
            with self.assertRaisesRegex(ValueError,'changed projection domain '+name):
                inventory(self.old,(kinds,proofs,changed,sha))

    def test_band_inputs_and_scope(self):
        rows=table(self.outputs['internal.tsv'])
        t={r['theorem'].split('.')[-1]:r for r in rows}
        self.assertEqual(t['rank_read_total']['domain'],'rz:Aligned vol:hp_det frame:hp_minor')
        self.assertEqual(t['rank_read_lock']['domain'],'vol:hp_det frame:hp_minor read:RankRead')
        self.assertEqual(t['rank_embed']['domain'],'rr:Aligned rs:Aligned frame:hp_minor nd:Not')
        self.assertEqual(t['sixth_distinct']['domain'],
                         'h:SixCounts pair:SixthPair neg:IntrinsicSum ux:IntrinsicSum vy:IntrinsicSum')
        self.assertEqual(t['sixth_list']['domain'],'pair:SixthPair neg:IntrinsicSum ux:IntrinsicSum vy:IntrinsicSum')
        self.assertEqual(t['sixth_primitive']['domain'],'pair:SixthPair h:SixCounts fixed:rpow_at')
        self.assertEqual(t['weight_value_sum']['domain'],
                         'root:MuSix first:WeightValue second:WeightValue ab:IntrinsicSum')
        self.assertEqual(t['weight_descent']['domain'],'h:SixCounts hm:Whole')
        self.assertEqual(t['weight_negate']['domain'],'mn:IntrinsicSum')
        self.assertEqual(t['weight_compensate']['domain'],
                         'h:SixCounts ha:Whole hk:rc_count hx:Whole weight:CentralWeight sum:IntrinsicSum')
        self.assertEqual(t['weight_tensor']['domain'],'mn:IntrinsicSum left:WeightTrivial right:WeightTrivial')
        self.assertEqual(t['band_parity']['domain'],'h:SixCounts cell:BandCell lab:BandLabel weight:CentralWeight')
        self.assertEqual(t['band_piece']['domain'],'km:Within')
        self.assertEqual(t['band_triangle']['domain'],'hl:rc_count le:IntrinsicSum')
        self.assertEqual(t['band_sum_laws']['supplied'],'w:rw_marked pin:DistinctAxis')
        self.assertEqual(t['band_dimension_sum']['domain'],
                         'seg:BandSegment le:IntrinsicSum nn:am_mul dn:am_mul total:other')
        self.assertEqual(t['band_injective']['domain'],
                         'cell:BandCell left:BandLabel right:BandLabel other:IntrinsicSum')
        self.assertEqual(t['band_tensor_common']['domain'],
                         'ha:Whole hk:rc_count hb:Whole hl:rc_count wa:CentralWeight wb:CentralWeight')
        self.assertEqual(t['band_tensor_opposite']['domain'],
                         'ap:IntrinsicSum pk:IntrinsicSum bq:IntrinsicSum ql:IntrinsicSum prod:BandTensor')
        for name,keys in [('sixth_list',{'151','152'}),('sixth_distinct',{'151','152'}),
                          ('rank_read_lock',{'150','151','153'}),('rank_embed',{'159','160'}),
                          ('band_dual',{'185','186','469','558'}),('weight_compensate',{'166','167','475','564'})]:
            self.assertEqual({r['key'] for r in rows if r['theorem'].endswith('.'+name)},keys)
        self.assertFalse({'155','172','174','189','192','279'} & {r['key'] for r in rows})

    def test_reject_hidden_band_inputs(self):
        kinds,proofs,applied,sha=self.now
        for name in ('rank_read_lock','weight_compensate','band_injective','band_tensor_opposite','band_dimension_sum'):
            n=next(n for n in proofs if n.endswith('.RH.'+name))
            changed=dict(applied)
            changed[n]=[list(range(len(proofs[n])))]
            with self.assertRaisesRegex(ValueError,'changed projection domain '+name):
                inventory(self.old,(kinds,proofs,changed,sha))

    def test_mirror_domains(self):
        rows=table(self.outputs['internal.tsv'])
        by_name={r['theorem'].split('.')[-1]:r for r in rows}
        self.assertEqual(by_name['gram_chart']['domain'],'rr:Aligned')
        self.assertEqual(by_name['gram_domain']['domain'],'ra:Aligned rb:Aligned rc:Aligned rd:Aligned')
        self.assertEqual(by_name['gram_reverse']['domain'],
                         'law:hs_reversal one:other two:other three:other four:other rs:am_star')
        self.assertTrue(by_name['hs_reversed_read']['theorem'].endswith('.Joint.hs_reversed_read'))
        self.assertEqual(by_name['hs_reversing_rigid']['domain'],'law:hs_reversal all:hs_defined')
        self.assertEqual(by_name['gram_scale']['domain'].count(':Not'),4)

    def test_record_volume_corrections(self):
        rows=table(self.outputs['internal.tsv'])
        self.assertEqual({r['key'] for r in rows if r['source_kind']=='definition'},
                         {'5','6','13','23','25','31','35','39','41','42','73','74','79','85','89','98',
                          '102','110','112','114','134','135','142','145','146','149','150','152','159',
                          '161','164','166','187','203','211','218',
                          '225','233','237','247','274','276','283','290','295'})
        limited = {'303':'finite section span','304':'finite section span','331':'two-face scale test only',
                   '276':'algebraic inputs only','277':'algebraic inputs only',
                   '15':'algebraic radial identity','371':'algebraic radial identity'}
        limited.update(dict.fromkeys(('152','153','166','167','187','188','295','296','470','475','559','564'),
                                     'signed characters on sixth roots'))
        limited.update(dict.fromkeys(('161','164','165','182','556','563'),
                                     'central weight arithmetic'))
        limited.update(dict.fromkeys(('162','283','474','562'),
                                     'bidegree labels only'))
        limited.update(dict.fromkeys(('168','169','183','184','190','468','557','565'),
                                     'tensor and dual labels only'))
        limited.update(dict.fromkeys(('179','181','185','186','467','469','555','558'),
                                     'grid labels only'))
        limited.update(dict.fromkeys(('163','176','177','180','194','285','473','546','561','632','672'),
                                     'finite label counts'))
        limited.update(dict.fromkeys(('150','151','159','160'),
                                     'determinant calculations only'))
        limited.update(dict.fromkeys(('9','13','14'),'algebraic chart response'))
        limited.update(dict.fromkeys(('10','11','12','403','425','426','494','495','591','604','688'),
                                     'algebraic curvature coefficients'))
        limited.update(dict.fromkeys(('35','36','37','38','39','40','41'),'internal counts'))
        limited.update(dict.fromkeys(('2','539','669'),'internal origin stabilizer'))
        limited.update(dict.fromkeys(('42','43','45','314','315','316','446','447','508','509','510','511'),
                                     'chosen homogeneous lift'))
        limited.update(dict.fromkeys(('46','47','500'),'internal weights'))
        limited.update(dict.fromkeys(('44','48','612','621','666','691'),'cancellation on represented points'))
        limited.update(dict.fromkeys(('63','615','616'),'quadrance substitution only'))
        limited.update(dict.fromkeys(('73','74','75','76','505','617'),'signed three-point readings'))
        limited.update(dict.fromkeys(('78','202'),'diagonal congruence'))
        limited.update(dict.fromkeys(('81','238'),'rescaling represented lifts'))
        limited.update(dict.fromkeys(('79','80','506','507'),'cycles and outgoing products'))
        limited.update(dict.fromkeys(('85','86','87','88','89','90','451','452','453','454','516',
                                      '517','518','519','619'),'signed carrier operators'))
        limited.update(dict.fromkeys(('234','480','575'),'centered determinant'))
        limited.update(dict.fromkeys(('233','235','237','239','481','576','643'),'represented three-point packets'))
        limited.update({'94':'projector covariance only','240':'signed Gram specialization','577':'determinant only'})
        limited.update(dict.fromkeys(('108','622'),'reversal of represented readings'))
        limited.update(dict.fromkeys(('203','204','290','291','477','567','568','569','636'),
                                      'positive diagonal normalization'))
        limited.update(dict.fromkeys(('207','674'),'represented minors of order three'))
        limited.update(dict.fromkeys(('209','211','212','213','214','484','581','638'),'single base vector'))
        limited.update(dict.fromkeys(('219','221','222','224','584'),'side poles on the signed carrier'))
        limited.update(dict.fromkeys(('225','226','571'),'finite Hermitian action'))
        limited.update(dict.fromkeys(('228','478','572'),'finite closed walks'))
        limited.update(dict.fromkeys(('242','243','483','579'),'second Newton identity'))
        limited.update(dict.fromkeys(('247','479'),'normalized signed form entries'))
        limited.update(dict.fromkeys(('259','260'),'two-point and three-point tests'))
        limited.update({'206':'normalized closed sums','218':'three-column cofactor action',
                        '249':'spokes at one base','252':'necessary conditions on triples',
                        '253':'ordered product on a triangle','268':'homogeneous diagonal signs',
                        '271':'compact residual on one pole','273':'pair bounds and diagonal domains',
                        '570':'normalized closed sums and order three minors','676':'three-point constant term',
                        '681':'normalization on each packet'})
        # Several items combine a character test with an independent
        # determinant or label calculation. Check each row at its own scope.
        by_name={'rank_read_lock':'determinant calculations only',
                 'band_piece':'bidegree labels only',
                 'band_tensor_common':'tensor and dual labels only',
                 'band_injective':'grid labels only',
                 'band_parity':'signed characters on sixth roots'}
        by_name.update(dict.fromkeys(('six_power_iff','six_ranks','sixth_pair','sixth_norm','sixth_cycle',
                                      'sixth_cases','sixth_distinct','sixth_list','sixth_primitive'),
                                     'sixth roots on rows'))
        for r in rows:
            if r['key'] in limited:
                self.assertEqual(r['convention'],by_name.get(r['theorem'].split('.')[-1],limited[r['key']]))
            else:
                self.assertIn(r['convention'],('as stated','slot corrected','adjoint corrected'))
        self.assertEqual({r['theorem'].split('.')[-1] for r in rows if r['convention'] in ('slot corrected','adjoint corrected')},
            {'hp_wrong_slot','volume_pole','hp_scaled_mixed','hp_covariance','volume_motion'})
        self.assertTrue(any(r['theorem'].endswith('.volume_spread') and r['key']=='133' for r in rows))

    def test_pencil_domains(self):
        rows={r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(rows['pencil_conjugate']['domain'].count(':Not'),1)
        self.assertIn('nd:Not',rows['pencil_conjugate']['domain'])
        self.assertEqual(rows['pencil_graph']['domain'].split()[-1],'read:LineCross')
        self.assertNotIn('am_star',rows['pencil_graph']['domain'])
        self.assertEqual(rows['cross_lifts']['domain'].count(':SameJoin'),4)
        self.assertEqual(rows['cross_domain']['domain'].count(':hp_axes'),5)
        self.assertEqual(rows['pencil_turn']['domain'],'-')

    def test_bisector_domains(self):
        rows = {r['theorem'].split('.')[-1]:r for r in table(self.outputs['internal.tsv'])}
        self.assertEqual(rows['bisector_iff']['domain'],'left:hs_read right:hs_read')
        self.assertNotIn('hs_read',rows['bisector_projective']['domain'])
        self.assertEqual(rows['bisector_projective']['domain'].count('SamePolar'),3)
        self.assertIn('all:hs_defined',rows['bisector_image']['domain'])
        self.assertNotIn('hs_defined',rows['bisector_motion']['domain'])

    def test_reject_vanishing_projection_domain(self):
        kinds,proofs,applied,sha = self.now
        n = next(n for n in proofs if n.endswith('.RH.polar_minimum'))
        changed = dict(applied)
        changed[n] = [list(range(len(proofs[n])))]
        with self.assertRaisesRegex(ValueError,'changed projection domain'):
            inventory(self.old,(kinds,proofs,changed,sha))

    def test_reject_missing_condition(self):
        data = deepcopy(self.old)
        data['source-conditions'][0]['key'] = '0'
        with self.assertRaisesRegex(ValueError,'orphan'):
            inventory(data,self.now)

    def test_reject_invented_supplier(self):
        data = deepcopy(self.old)
        data['history-coverage'][0]['signed_suppliers'] = 'unproved_source'
        with self.assertRaisesRegex(ValueError,'unknown proposed supplier'):
            inventory(data,self.now)


if __name__=='__main__':
    unittest.main()
