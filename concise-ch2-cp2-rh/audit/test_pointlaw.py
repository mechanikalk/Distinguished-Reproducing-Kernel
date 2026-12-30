"""Check the replay graph and the point criterion and its forward and reverse proofs."""
import gzip
import json
import unittest

import check_pointlaw as a


class PointLawChecks(unittest.TestCase):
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
        del args[self.ns+'pointlaw_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_retains_previous_layer(self):
        for name in ('contactlaw_inputs','contactlaw_select','contactlaw_exists','coupled_inputs','coupled_select','coupled_exists','germ_closure','unitrow_inputs','unitrow_select','unitrow_exists','recenter_select','recenter_motion','recenter_unmarked','recenter_exists'):
            k=self.ns+name
            rs=self.rows.copy()
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rs)

    def test_scope(self):
        new,stats,links=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(187,11))
        self.assertEqual(stats['new_items'],{})
        self.assertEqual(new,(a.prior.OUT/'claims.tsv').read_bytes())
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(links,(a.OUT/'comparisons.tsv').read_bytes())

    def test_same_hypothesis(self):
        def heading(name):
            path,_,_=self.loc[self.ns+name]
            src=(a.ROOT/(path+'.lean')).read_text()
            return src.split('theorem '+name+' (h : ',1)[1].split(') :\n    ',1)
        h,motion=heading('pointlaw_inputs')
        for label in ['pointlaw_select','pointlaw_motion','pointlaw_closure']:
            self.assertEqual(h,heading(label)[0])
        self.assertEqual(motion.split(' :=')[0],heading('unitrow_inputs')[1].split(' :=')[0])
        self.assertEqual(heading('pointlaw_motion')[1].split(' :=')[0],
                         heading('unitrow_motion')[1].split(' :=')[0])
        self.assertEqual(h.split(' ∧\n    ',1)[1],heading('pointlaw_extract')[0])
        for required in ('(∃ x y, Q x y)','∀ r k t x, Q k t ↔ ∃ o d z a u',
                         'ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z',
                         '∀ i j b c, JointProjection Q i j b c →',
                         '∀ i, Contact.A Q i z → Contact.A Q i a',
                         'Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x',
                         '∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a'):
            self.assertIn(required,h)
        for banned in ('Contact.Match','Contact.Motion','Contact.Paired','PairLink','ProjectionLink',
                       'RawRead','Q e e','LocalStep','PathTurn','IntrinsicSum','hs_perp_motion',
                       'sgl_frame','rax_solution','DistinctAxis','hs_cube','am_mul','datum',
                       'X →','→ Prop','∃ H','∀ H'):
            self.assertNotIn(banned,h)

    def test_input_dependences(self):
        import copy
        for label in ['pointlaw_select','pointlaw_motion','pointlaw_closure']:
            for name in ['RawRead','PathTurn','LocalStep','PairLink','PathReturn']:
                args=self.args.copy()
                key=self.ns+label
                args[key]=copy.deepcopy(args[key])
                inputs=next(ds for v,p,_,ds in args[key][1] if v=='h' and p)
                if name=='PathReturn':
                    inputs.remove(self.ns+name)
                else:
                    inputs.append(self.ns+name)
                with self.assertRaisesRegex(ValueError,'missing direct test'):
                    a.criterion(self.ns,self.rows,args)

    def test_path(self):
        for target,expected,excluded in [
            ('pointlaw_separate',{'pointlaw_read','pointlaw_entry','pointlaw_edge'},
             {'pointlaw_recover','pointlaw_four','contactlaw_inputs','LocalStep','rax_solution','RawRead'}),
            ('pointlaw_reach',{'pointlaw_detect','pointlaw_internal','ge_touch','reread_names'},
             {'contactlaw_fixed','unitrow_inputs','rax_solution','LocalStep','PathTurn'}),
            ('pointlaw_inputs',{'pointlaw_extract','pointlaw_reach','contactlaw_inputs','unitrow_inputs'},
             {'pointlaw_recover','pointlaw_axis','unitrow_criterion','rax_solution','hs_member','IntrinsicSum'}),
            ('pointlaw_select',{'pointlaw_extract','contactlaw_select','pointlaw_fold','hs_exact_equations'},
             {'datum','DistinctAxis','pointlaw_exists','hs_direct_datum'}),
            ('pointlaw_closure',{'pointlaw_select','incidence_equation','incidence_repeat','pointlaw_three',
                                 'pointlaw_bounded','incidence_sum','hs_member_rule'},
             {'DistinctAxis','datum','pointlaw_exists','hs_direct_datum','Fld'})]:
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
        todo=[self.ns+'ThreeProjections']
        while todo:
            name=todo.pop()
            if name in names or name in {'Or','And','False','Iff','Not','Exists','Eq'}:
                continue
            names.add(name)
            todo.extend(self.rows[name][3])
        self.assertEqual(names,{self.ns+'ThreeProjections',self.ns+'JointProjection','Contact.A','Contact.Row','Contact.Agree'})

    def test_hidden_assumption(self):
        for hidden in ('Contact.Paired','Contact.Motion',self.ns+'PairLink'):
            rows=self.rows.copy()
            n=self.ns+'ReturnMatch'
            rows[n]=list(rows[n])
            rows[n][3]=rows[n][3]+[hidden]
            with self.assertRaisesRegex(ValueError,'changed comparison definitions'):
                a.criterion(self.ns,rows,self.args)

    def test_missing_proof(self):
        rows=self.rows.copy()
        k=self.ns+'pointlaw_inputs'
        rows[k]=list(rows[k])
        rows[k][3]=rows[k][4]
        with self.assertRaises(ValueError):
            self.check_graph(rows=rows)


if __name__=='__main__':
    unittest.main()
