"""Check the replay graph and the unit-row proof and its relation to the archived selection."""
import gzip
import json
import unittest

import check_unitrow as a


class UnitRowChecks(unittest.TestCase):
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
        del args[self.ns+'unitrow_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_retains_previous_layer(self):
        for name in ('transit_inputs','recenter_select','recenter_motion','recenter_unmarked','recenter_exists'):
            k=self.ns+name
            rs=self.rows.copy()
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rs)

    def test_no_new_historical_claim(self):
        new,stats=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(185,13))
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(new,(a.prior.OUT/'claims.tsv').read_bytes())

    def test_same_tests(self):
        def heading(name):
            path,_,_=self.loc[self.ns+name]
            src=(a.ROOT/(path+'.lean')).read_text()
            return src.split('theorem '+name+' (h : ',1)[1].split(') :\n    ',1)
        unmarked,acts=heading('recenter_motion')
        small,conclusion=heading('unitrow_motion')
        self.assertEqual(acts.split(' :=')[0],conclusion.split(' :=')[0])
        self.assertEqual(heading('unitrow_inputs')[0],small)
        self.assertEqual(heading('unitrow_select')[0],small)
        self.assertEqual(heading('unitrow_expand')[0],small.split(' ∧\n    ',1)[1])
        self.assertEqual(heading('unitrow_expand')[1].split(' :=')[0],unmarked.split(' ∧\n    ',1)[1])
        self.assertEqual(small.split(' ∧\n    ∀ x y t,')[1],
                         unmarked.split(' ∧\n    ∀ x y t,')[1].replace('Q y t ↔','Q t y ↔'))
        for test in ('(∃ x y, Q x y)','∀ k x, Q k k →','H k i → G x j',
                     'Q t y ↔ ∃ o a z','PairLink Q x y a o'):
            self.assertIn(test,small)
        for word in ('∀ k x y','∀ i, Q i i',' e ','LocalStep','PathTurn','Slide','IntrinsicSum',
                     'hs_perp_motion','sgl_frame','rax_solution','Contact.Agree','ProjectionLink',
                     'Normalizes','DistinctAxis','PathLevel','datum'):
            self.assertNotIn(word,small)

    def test_cubic_graphs(self):
        path,_,_=self.loc[self.ns+'unitrow_select']
        src=(a.ROOT/(path+'.lean')).read_text().split('theorem unitrow_select ',1)[1]
        graph=src.split('let add',1)[1].split('rax_solution',1)[0]
        self.assertIn('Origin Q o ∧ PairLink Q o a x y',graph)
        self.assertIn('mul c c d ∧ mul c d r ∧ mul r b a',graph)
        self.assertIn('S z e a',graph)
        self.assertIn('S t b e ∨ (S t e o ∧ Origin Q b)',graph)
        for dep in ('RawRead','IntrinsicSum','am_mul','hs_cube','DistinctAxis','PathLevel','datum'):
            self.assertNotIn(dep,graph)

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
        k=self.ns+'unitrow_inputs'
        rows[k]=list(rows[k])
        rows[k][3]=rows[k][4]
        with self.assertRaises(ValueError):
            self.check_graph(rows=rows)

    def test_forward_path(self):
        for target,needed,forbidden in [
          ('unitrow_cover',{'PairLink','recenter_cancel','transit_edge'},
           {'RawRead','Motion','Paired','LocalStep','PathTurn','IntrinsicSum'}),
          ('unitrow_reverse',{'PairLink','recenter_rev'},
           {'RawRead','Paired','Motion','unitrow_symmetry'}),
          ('unitrow_diagonal',{'unitrow_shared','unitrow_positive','unitrow_decide'},
           {'unitrow_total','unitrow_cells','act_loop','rax_solution'}),
          ('unitrow_expand',{'unitrow_diagonal','unitrow_total','unitrow_order','unitrow_reverse'},
           {'Slide','table_inputs','LocalStep','PathTurn','IntrinsicSum'}),
          ('unitrow_inputs',{'unitrow_expand','recenter_inputs','transit_inputs','table_inputs'},
           {'transit_value','transit_motion','IntrinsicSum','rax_solution','sgl_frame','rw_marked',
            'hs_perp_motion','table_necessary','unitrow_unmarked','unitrow_criterion'}),
          ('unitrow_select',{'unitrow_inputs','unitrow_fold','unitrow_formula','hs_exact_equations','hs_group_duality'},
           {'hs_direct_datum','table_select','DistinctAxis','datum','unitrow_exists','hs_exact_criterion'})]:
            seen=set()
            todo=[self.ns+target]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            hits={n.split('.')[-1] for n in seen}
            self.assertFalse(forbidden & hits,target)
            self.assertTrue(needed<=hits,(target,needed-hits))


if __name__=='__main__':
    unittest.main()
