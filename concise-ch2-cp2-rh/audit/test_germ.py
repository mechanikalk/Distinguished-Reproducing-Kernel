"""Check the replay graph and the joint comparison, motion proof and formal coefficient."""
import gzip
import json
import unittest

import check_germ as a


class CoupledChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base=a.verify.foundation()
        import replay
        cls.ns=replay.NS
        cls.loc,_=a.local_sources(base,replay)
        def ledger(out):
            return json.loads(gzip.decompress((out/'kernel.json.gz').read_bytes()))
        old,earlier,*_=ledger(a.prior.OUT)
        cls.old={v[0]:v for v in old}
        cls.earlier={v[0]:v for v in earlier}
        data,args,cls.groups,cls.extra,*_=ledger(a.OUT)
        cls.rows={r[0]:r for r in data}
        cls.args={r[0]:r for r in args}

    def check_graph(self,rows=None,args=None,groups=None,old=None):
        a.inventory(self.ns,self.loc,self.old if old is None else old,self.earlier,
            list((rows if rows is not None else self.rows).values()),
            list((args if args is not None else self.args).values()),
            self.groups if groups is None else groups,self.extra)

    def test_clean(self):
        self.check_graph()

    def test_proof_inputs(self):
        for name in a.REQUIRES:
            with self.subTest(name=name):
                args=self.args.copy()
                key=self.ns+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'coupled_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_retains_previous_layer(self):
        for name in ('unitrow_inputs','unitrow_select','unitrow_exists','recenter_select','recenter_motion','recenter_unmarked','recenter_exists'):
            k=self.ns+name
            rs=self.rows.copy()
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rs)

    def test_scope(self):
        new,stats,links=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(186,12))
        self.assertEqual(stats['new_items'],{'289':'partial'})
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(links,(a.OUT/'comparisons.tsv').read_bytes())
        old=(a.prior.OUT/'claims.tsv').read_text().splitlines()
        rows=new.decode().splitlines()
        self.assertEqual(len(rows),len(old))
        for oldrow,row in zip(old[1:],rows[1:]):
            before=oldrow.split('\t')
            after=row.split('\t')
            self.assertEqual(before[:-2],after[:-3])
            self.assertEqual(before[-1],after[-1])
            if after[0]!='289':
                self.assertEqual(after[-3:-1],['-',before[-2]])

    def test_missing_quadratic_proof(self):
        args=self.args.copy()
        del args[self.ns+'germ_radius']
        with self.assertRaisesRegex(ValueError,'missing supplier'):
            a.historical(self.ns,args)

    def test_same_hypothesis(self):
        def heading(name):
            path,_,_=self.loc[self.ns+name]
            src=(a.ROOT/(path+'.lean')).read_text()
            return src.split('theorem '+name+' (h : ',1)[1].split(') :\n    ',1)
        h,motion=heading('coupled_inputs')
        self.assertEqual(h,heading('coupled_select')[0])
        self.assertEqual(h,heading('germ_closure')[0])
        self.assertEqual(motion.split(' :=')[0],heading('unitrow_inputs')[1].split(' :=')[0])
        self.assertEqual(h.split(' ∧\n    ',1)[1],heading('coupled_extract')[0])
        for required in ('(∃ x y, Q x y)','∀ e x, ∃ u v','Contact.Match Q u e e v',
                         'H e i → G x j → ∀ k a r t','Q k t ∧ Contact.A Q k a',
                         'PairLink Q r k d o ∧ PairLink Q d o r z','Q t z ∧ RawRead Q z v u a'):
            self.assertIn(required,h)
        self.assertEqual(h.count('RawRead'),1)
        self.assertEqual(h.count('↔'),1)
        for banned in ('Q e e','LocalStep','PathTurn','IntrinsicSum','hs_perp_motion',
                       'sgl_frame','rax_solution','DistinctAxis','hs_cube','am_mul','datum'):
            self.assertNotIn(banned,h)

    def test_missing_reference(self):
        import copy
        args=self.args.copy()
        key=self.ns+'coupled_select'
        args[key]=copy.deepcopy(args[key])
        inputs=next(ds for v,p,_,ds in args[key][1] if v=='h' and p)
        inputs.remove(self.ns+'PairLink')
        with self.assertRaisesRegex(ValueError,'missing direct test'):
            a.criterion(self.ns,self.rows,args)

    def test_path(self):
        for target,expected,excluded in [
            ('coupled_symmetry',{'coupled_row','coupled_reference','coupled_witness'},
             {'unitrow_reverse','table_recover','coupled_extract','unitrow_expand'}),
            ('coupled_inputs',{'coupled_extract','unitrow_inputs','transit_inputs','recenter_inputs'},
             {'coupled_reassemble','unitrow_criterion','rax_solution','hs_member','IntrinsicSum'}),
            ('coupled_select',{'coupled_extract','unitrow_select','coupled_fold','hs_exact_equations'},
             {'datum','DistinctAxis','coupled_exists','hs_direct_datum'}),
            ('germ_closure',{'coupled_select','germ_diagonal','germ_scale','germ_remainder',
                              'germ_radius','germ_polynomial','germ_expansion','hs_member_rule'},
             {'DistinctAxis','datum','coupled_exists','hs_direct_datum','polar_contrast_laws'})]:
            seen=set()
            todo=[self.ns+target]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            hits={n.split('.')[-1] for n in seen}
            self.assertFalse(excluded & hits,(target,excluded & hits))
            self.assertTrue(expected<=hits,(target,expected-hits))

    def test_projection_uses_only_directions(self):
        names=set()
        todo=[self.ns+'PairLink']
        while todo:
            name=todo.pop()
            if name in names or name in {'Or','And','False','Iff','Not','Exists','Eq'}:
                continue
            names.add(name)
            todo.extend(self.rows[name][3])
        self.assertEqual(names,{self.ns+'PairLink','Contact.A','Contact.Row','Contact.Agree'})

    def test_missing_proof(self):
        rows=self.rows.copy()
        k=self.ns+'coupled_inputs'
        rows[k]=list(rows[k])
        rows[k][3]=rows[k][4]
        with self.assertRaises(ValueError):
            self.check_graph(rows=rows)


if __name__=='__main__':
    unittest.main()
