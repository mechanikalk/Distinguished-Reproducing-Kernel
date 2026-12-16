"""Regression tests for the archival path audit. No compiler or subprocess."""
import unittest
import json
from copy import deepcopy
from combined import SIGNED, NS, reconcile, coverage, search_coverage, geometry, declaration_rows, verify_bridge
from audit import atom, ledger, routes, PREFIX

class PathChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db, cls.args = ledger()
        rows, steps = routes(cls.db,cls.args)
        cls.paths={(a,b):p for a,b,_,p in rows[1:]}
        cls.steps={(a,b,n.split('.')[-1],d) for a,b,_,n,d in steps[1:]}

    def test_separate_names(self):
        self.assertIn(('ContactInput.datum','ReturnInput.datum','sgl_previous','mp'),self.steps)
        self.assertEqual(self.paths['ContactInput.datum','rows'],'op_prior.mpr rw_joint.mp.1')
        self.assertNotIn(('rows','ContactInput.datum'),self.paths)
        self.assertNotIn(('rows','∃ rf_solution'),self.paths)

    def test_projection_and_marks(self):
        self.assertIn(('phase','rows','rw_joint','mp.1'),self.steps)
        self.assertIn(('phase','∃ sgl_frame','rw_joint','mp.2'),self.steps)
        self.assertNotIn(('rows','phase'),self.paths)
        self.assertIn(('rows','∃ rax_solution'),self.paths)
        self.assertNotIn(('rows','rax_solution'),self.paths)

    def test_qualifications(self):
        a='Concise.ContactInput.rows'
        for text in ['¬ '+a+' Q',a+' R',a+' Q → False','∃ a, '+a+' Q',
                     '∃ x y, '+a+' Q y x',a+' Q ∨ False','∃ Q, '+a+' Q Q']:
            self.assertIsNone(atom(text,self.db),text)

    def test_no_lost_conditions(self):
        a='Concise.ContactInput.rows Q'
        b='Concise.ContactInput.datum Q'
        for i,text in enumerate([a+' ↔ '+b+' ∨ False',a+' → True → '+b,
                                 a+' ↔ ¬ '+b, a+' → '+b+' ∧ True → False',
                                 '(∃ x, '+a+') → '+b,a+' → '+b.replace(' Q',' R')]):
            self.db['test']=('Test','theorem',PREFIX+text,[])
            try:
                _,steps=routes(self.db,{**self.args,'test':([],[])})
                self.assertFalse(any(row[3]=='test' for row in steps), (i,text))
            finally:
                del self.db['test']

    def test_recorded_inputs(self):
        def heads(alias):
            [(args,_)]=[v for n,v in self.args.items() if n.endswith('.'+alias)]
            return [h.split('.')[-1] for x,b,h,t in args if b]
        for n in ['an_from_rows','rd_from_rows','ah_arithmetic','ah_geometry']:
            self.assertEqual(heads(n),['rows'])
        for n in ['ent_exists','sgl_exists','rax_model','cl_real','cl_skew']:
            self.assertEqual(heads(n),[])

class CombinedChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db, cls.args = ledger()
        cls.report = json.loads((SIGNED/'standalone/bridge-receipt.json').read_text())['result']

    def reject(self, edit, error):
        data = deepcopy(self.report)
        edit(data)
        with self.assertRaisesRegex(ValueError, error):
            reconcile(self.db, self.args, data)

    def test_stream_covers_every_section(self):
        source,roots,_,_ = verify_bridge.assemble()
        driver,body = verify_bridge.split_stream(source)
        self.assertTrue(driver.startswith('import Lean.Replay'))
        self.assertNotIn('-- begin Signed',driver)
        self.assertIn('elabCommandTopLevel',driver)
        self.assertIn('mkEmptyEnvironment 0',driver)
        self.assertEqual(body.count('-- begin Signed'),len(verify_bridge.MODS))
        self.assertEqual(len(roots),1962)
        self.assertNotIn('Drk.Logicality.NativeArithmetic',body)
        self.assertEqual(body.count('-- search '),21)
        with self.assertRaisesRegex(ValueError,'incomplete search input'):
            verify_bridge.split_stream(source.replace('-- search RowProduct','-- skipped RowProduct'))
        for name in ('SignedExactScan','SignedExactProbes','SignedExactLogic','SignedExactNull',
                     'SignedExactAdmission','SignedExactReport','SignedExactExchange',
                     'SignedExactExchangeProof','SignedExactExchangeReturn','SignedExactTruth',
                     'SignedExactSquareGap','SignedExactRotation','SignedExactMultiplication',
                     'SignedExactLocal','SignedExactDecision','SignedExactSlice','SignedExactSliceTest',
                     'SignedExactMiddle','SignedExactActions','SignedExactQuiet',
                     'SignedExactTableDirection','SignedExactTableSlice'):
            marker = '-- begin '+name+'\n'
            self.assertEqual(body.count(marker),1)
            self.assertEqual(body.split(marker)[0].count('\n'),source.split(marker)[0].count('\n'))
        with self.assertRaisesRegex(ValueError,'ambiguous stream delimiters'):
            verify_bridge.split_stream(source+verify_bridge.END_STEPS)
        with self.assertRaisesRegex(ValueError,'incomplete streamed proof body'):
            verify_bridge.split_stream(source.replace('-- begin SignedExactScan','-- dropped'))

    def test_no_missing_readbacks(self):
        self.reject(lambda r: r.__setitem__(3,r[3]-1), 'incomplete registration')

    def test_no_duplicate_names(self):
        self.reject(lambda r: r[-2].append(r[-2][0]), '.*')

    def test_no_unknown_dependencies(self):
        self.reject(lambda r: r[-2][0][2].append('missing.name'), 'unresolved dependency')

    def test_selection_requires_exactly_the_datum(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_joint_selection')
            args.append(['extra',True,'True',[]])
        self.reject(change,'hs_exact_joint_selection')

    def test_geometry_requires_exactly_the_datum(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_geometry')
            args.append(['measurement',True,'True',[]])
        self.reject(change,'hs_exact_geometry')

    def test_no_extra_geometric_data(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_expansion')
            args.insert(2,['chart',False,'Some.Chart',[]])
        self.reject(change,'hs_exact_expansion')

    def test_input_equivalence_has_no_witness_parameter(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_one_table')
            args.append(['F',False,'forall',[]])
        self.reject(change,'hs_exact_one_table')

    def test_unconditional_recorded_model(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_recorded_model')
            args.append(['Z',False,'sort',[]])
        self.reject(change,'hs_exact_recorded_model')

    def test_literal_scan_has_no_hidden_geometry(self):
        groups,args,_ = reconcile(self.db,self.args,self.report)
        base = NS+'hs_exact_scan'
        self.assertEqual({n for n in groups[base] if n.startswith('Concise.')},{base})
        self.assertEqual([a[2] for a in args[NS+'hs_exact_live_record'] if a[1]],[base])
        self.assertEqual(len(args[NS+'hs_exact_scan_datum']),2)
        self.assertEqual(len(args[NS+'hs_exact_rows_identity']),2)
        self.assertEqual(len(args[NS+'hs_exact_admission_pairs']),2)
        for name in ('hs_exact_null','hs_exact_real_separation','hs_exact_skew_separation',
                     'hs_exact_incomparable'):
            self.assertFalse(args[NS+name])

    def test_literal_scan_rejects_library_data(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_scan')
            deps.append('Nat')
        self.reject(change,'literal scan vocabulary')

    def test_movement_frame_precedes_arithmetic(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_scan_split')
            deps.append(NS+'am_mul')
        self.reject(change,'frame depends on recovered arithmetic')

    def test_normalization_precedes_kernel_construction(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_scan_normal')
            deps.append(NS+'rax_solution')
        self.reject(change,'direct recovery depends on a kernel')

    def test_converse_avoids_earlier_table_solution(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_scan_build')
            deps.append(NS+'rf_solution')
        self.reject(change,'direct recovery depends on a kernel')

    def test_exchange_is_a_relational_input(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_exchange')
            deps.append(NS+'hs_exact_scan')
        self.reject(change,'literal exchange vocabulary')

    def test_order_proof_avoids_multiplication(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_exchange_iff')
            deps.append(NS+'am_mul')
        self.reject(change,'order equivalence uses recovered geometry')

    def test_action_proof_avoids_chart_and_squares(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_action_algebra')
            deps.append(NS+'hs_rectangle')
        self.reject(change,'action proof imports geometric recovery')

    def test_scalar_axis_does_not_require_symmetry(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_axis_product_laws')
            args.append(['sym',True,'forall',[]])
        self.reject(change,'unexpected scalar premise')

    def test_cannot_import_transverse_direction(self):
        def change(r):
            deps = next(d for n,_,d in r[-2] if n==NS+'hs_exact_local')
            deps.append(NS+'hs_exact_exchange')
        self.reject(change,'shorter test imports full recovery')

    def test_middle_does_not_assume_the_solution(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_local_middle')
            args.append(['sol',True,NS+'rax_solution',[]])
        self.reject(change,'hs_exact_local_middle')

    def test_undecided_slice_takes_no_decision(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_slice_choice')
            args.append(['decided',True,'Or',[]])
        self.reject(change,'hs_exact_slice_choice')

    def test_decision_strength_has_no_extra_premise(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_local_rule')
            args.append(['em',True,'forall',[]])
        self.reject(change,'universal decision equivalence has a premise')

    def test_truth_has_no_extensionality_premise(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_truth')
            args.append(['ext',True,'forall',[]])
        self.reject(change,'hs_exact_truth')

    def test_every_middle_point_requires_no_extra_choice(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_exchange_fold')
            args.append(['i',False,'other',[]])
        self.reject(change,'hs_exact_exchange_fold')

    def test_extra_axis_or_model_rejected(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_live_record')
            args.append(['axis',True,'DistinctAxis',[]])
        self.reject(change,'hs_exact_live_record')

    def test_comparison_examples_closed(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_incomparable')
            args.append(['witness',False,'sort',[]])
        self.reject(change,'hs_exact_incomparable')

    def test_all_theorems_and_edges_are_indexed(self):
        groups,args,summary = reconcile(self.db,self.args,self.report)
        rows = declaration_rows(self.db,self.report,groups,args)[1:]
        self.assertEqual(len(rows),summary[3][1])
        self.assertEqual(sum(r[3]=='theorem' for r in rows),summary[3][2])
        self.assertEqual(sum(r[7] for r in rows if r[3]=='theorem'),summary[3][-1])
        ids = {r[0]:r[1] for r in rows}
        self.assertEqual(len(ids),len(rows))
        delta = {n:d for n,_,d in self.report[-2]}
        for r in rows:
            n = r[1]
            refs = [ids[int(s)] for s in r[-1].split(',')] if r[-1]!='-' else []
            self.assertEqual(refs,sorted(delta[n] if n in delta else self.db[n][3]))
            if n in args:
                got=[]
                for entry in r[8].split(',') if r[8]!='-' else []:
                    p,name,head=entry.split(':')
                    got.append((int(p),name,ids[int(head)] if head.isdigit() else head))
                self.assertEqual(got,[(i,x,h) for i,(x,t,h,_) in enumerate(args[n],1) if t])
        for i,s in enumerate(('action_algebra','exchange_iff','scan_split','exchange_datum','exchange_fold'),9):
            self.assertEqual({r[1] for r in rows if r[i]},groups[NS+'hs_exact_'+s])

        for i,s in enumerate(('hs_axis_product_laws','hs_exact_local_possible',
                              'hs_exact_local_selection','hs_exact_slice_choice','hs_exact_local_rule'),14):
            self.assertEqual({r[1] for r in rows if r[i]},groups[NS+s])

    def test_signed_coverage(self):
        groups,args,_ = reconcile(self.db,self.args,self.report)
        rows = coverage(groups,args)[1:]
        self.assertEqual(len(rows),1590)
        self.assertEqual(sum(row[2]=='theorem' for row in rows),1464)
        self.assertTrue(all(row[4]=='checked' and row[-1]=='pending' for row in rows))
        del groups[NS+'hs_geometry']
        with self.assertRaisesRegex(ValueError,'missing signed declaration'):
            coverage(groups,args)

    def test_search_coverage(self):
        groups,args,_ = reconcile(self.db,self.args,self.report)
        rows = search_coverage(groups,args)[1:]
        self.assertEqual(len(rows),355)
        self.assertEqual(sum(row[2]=='theorem' for row in rows),248)
        self.assertEqual(len(set(row[0] for row in rows)),21)
        self.assertTrue(all(row[5]=='checked' and row[-1]=='pending' for row in rows))
        self.assertTrue(any(row[3]!=row[4] for row in rows))
        self.assertTrue(all(row[3].replace('Drk.Logicality.NativeArithmetic',
                                           'Concise.ReplayArithmetic')==row[4] for row in rows))
        self.assertEqual({row[2] for row in rows if '.scOne_complete' in row[3]}, {'def'})
        del groups[NS+'sr_solution']
        with self.assertRaisesRegex(ValueError,'missing search declaration'):
            search_coverage(groups,args)

    def test_no_hidden_recovery_in_direction(self):
        def change(r):
            deps=next(d for n,_,d in r[-2] if n==NS+'hs_exact_table_direction')
            deps.append(NS+'hs_exact_local_possible')
        self.reject(change,'direction assumes a completed geometry')

    def test_table_rule_closed(self):
        def change(r):
            args=next(a for n,_,a in r[-1] if n==NS+'hs_exact_table_rule')
            args.append(['extra',True,'True',[]])
        self.reject(change,'hs_exact_table_rule')

    def test_counting_requires_only_solution(self):
        def change(r):
            args=next(a for n,_,a in r[-1] if n==NS+'sr_solution')
            args.append(['extra',True,'True',[]])
        self.reject(change,'counting rows require more')

    def test_geometry_index(self):
        groups,_,_ = reconcile(self.db,self.args,self.report)
        fields=geometry(groups)
        self.assertEqual(len(fields),126)
        self.assertEqual(fields[1][3:5],('edgeReturn Q','input'))
        self.assertEqual(fields[2][3:5],('rax_solution Q e K L','sol'))
        self.assertEqual(fields[124][-1],'hp_lagrange,hp_line_basis,hp_line_iff')
        self.assertIn('hp_dependence',fields[125][-1])
        for n,k in [('hs_report','hs_geometry'),('hs_exact_recorded_model','hs_report')]:
            altered = dict(groups)
            altered[NS+n] = groups[NS+n] - {NS+k}
            with self.assertRaisesRegex(ValueError,'missing geometry dependency'):
                geometry(altered)

    def test_helper_premises_included(self):
        groups,args,_ = reconcile(self.db,self.args,self.report)
        self.assertIn('Fin.isLt',args)
        self.assertNotIn('Fin.isLt',groups)
        def omit(r):
            r[-1][:] = [row for row in r[-1] if row[0]!='Fin.isLt']
        self.reject(omit,'incomplete premise audit')

    def test_common_model_has_no_parameters(self):
        def change(r):
            args = next(a for n,k,a in r[-1] if n==NS+'hs_exact_common_model')
            args.append(['carrier',False,'sort',[]])
        self.reject(change,'hs_exact_common_model')

    def test_independent_model(self):
        groups,_,summary = reconcile(self.db,self.args,self.report)
        self.assertEqual(summary[1][2] + summary[2][2],summary[3][2])
        self.assertEqual(summary[3][2],self.report[3])
        for name in ['hs_exact_joint_selection','hs_exact_arithmetic','hs_exact_geometry',
                     'hs_exact_separate','hs_exact_expansion','hs_exact_record_strength']:
            self.assertNotIn(NS+'sgl_exists',groups[NS+name])
        self.assertIn(NS+'sgl_exists',groups[NS+'hs_exact_joint_model'])
        self.assertIn(NS+'sgl_exists',groups[NS+'hs_exact_geometry_model'])

if __name__=='__main__':
    unittest.main()
