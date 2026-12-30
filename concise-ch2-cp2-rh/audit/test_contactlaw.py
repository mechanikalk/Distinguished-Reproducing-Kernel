"""Check the replay graph and the contact equation, motion proof and Schur calculation."""
import gzip
import json
import unittest

import check_contactlaw as a


class ContactLawChecks(unittest.TestCase):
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
        del args[self.ns+'contactlaw_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_retains_previous_layer(self):
        for name in ('coupled_inputs','coupled_select','coupled_exists','germ_closure','unitrow_inputs','unitrow_select','unitrow_exists','recenter_select','recenter_motion','recenter_unmarked','recenter_exists'):
            k=self.ns+name
            rs=self.rows.copy()
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rs)

    def test_scope(self):
        new,stats,links=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(187,11))
        self.assertEqual(stats['new_items'],{'230':'partial'})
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
            if after[0]!='230':
                self.assertEqual(after[-3:-1],['-',before[-2]])

    def test_missing_schur_proof(self):
        args=self.args.copy()
        del args[self.ns+'contactlaw_third']
        with self.assertRaisesRegex(ValueError,'missing supplier'):
            a.historical(self.ns,args)

    def test_same_hypothesis(self):
        def heading(name):
            path,_,_=self.loc[self.ns+name]
            src=(a.ROOT/(path+'.lean')).read_text()
            return src.split('theorem '+name+' (h : ',1)[1].split(') :\n    ',1)
        h,motion=heading('contactlaw_inputs')
        for label in ['contactlaw_select','contactlaw_motion','contactlaw_closure']:
            self.assertEqual(h,heading(label)[0])
        self.assertEqual(motion.split(' :=')[0],heading('unitrow_inputs')[1].split(' :=')[0])
        self.assertEqual(heading('contactlaw_motion')[1].split(' :=')[0],
                         heading('unitrow_motion')[1].split(' :=')[0])
        self.assertEqual(h.split(' ∧\n    ',1)[1],heading('contactlaw_extract')[0])
        for required in ('(∃ x y, Q x y)','∀ r k t x, Q k t ↔ ∃ o d z a u',
                         'PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z',
                         'Origin Q a ∨ ∃ H G','Contact.A Q z y',
                         '∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a'):
            self.assertIn(required,h)
        self.assertEqual(h.count('↔'),1)
        for banned in ('RawRead','Q e e','Contact.A Q z u','Contact.A Q z v','LocalStep',
                       'PathTurn','IntrinsicSum','hs_perp_motion','sgl_frame','rax_solution',
                       'DistinctAxis','hs_cube','am_mul','datum'):
            self.assertNotIn(banned,h)

    def test_input_dependences(self):
        import copy
        for label in ['contactlaw_select','contactlaw_motion','contactlaw_closure']:
            for name in ['RawRead','PathTurn','LocalStep','PairLink']:
                args=self.args.copy()
                key=self.ns+label
                args[key]=copy.deepcopy(args[key])
                inputs=next(ds for v,p,_,ds in args[key][1] if v=='h' and p)
                if name=='PairLink':
                    inputs.remove(self.ns+name)
                else:
                    inputs.append(self.ns+name)
                with self.assertRaisesRegex(ValueError,'missing direct test'):
                    a.criterion(self.ns,self.rows,args)

    def test_path(self):
        for target,expected,excluded in [
            ('contactlaw_point',{'contactlaw_internal','contactlaw_unique','contactlaw_project'},
             {'unitrow_inputs','contactlaw_extract','contactlaw_criterion','rax_solution','RawRead'}),
            ('contactlaw_extract',{'contactlaw_opposite','contactlaw_invariant','contactlaw_uniform'},
             {'contactlaw_recover','unitrow_inputs','rax_solution','LocalStep','PathTurn'}),
            ('contactlaw_inputs',{'contactlaw_extract','unitrow_inputs','transit_inputs','recenter_inputs'},
             {'contactlaw_recover','unitrow_criterion','rax_solution','hs_member','IntrinsicSum'}),
            ('contactlaw_select',{'contactlaw_extract','unitrow_select','contactlaw_fold','hs_exact_equations'},
             {'datum','DistinctAxis','contactlaw_exists','hs_direct_datum'}),
            ('contactlaw_closure',{'contactlaw_select','contactlaw_third','hp_contract','hp_adjugate',
                                   'contactlaw_factor','contactlaw_normalize','hs_member_rule'},
             {'DistinctAxis','datum','contactlaw_exists','hs_direct_datum','Fld'})]:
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
        k=self.ns+'contactlaw_inputs'
        rows[k]=list(rows[k])
        rows[k][3]=rows[k][4]
        with self.assertRaises(ValueError):
            self.check_graph(rows=rows)


if __name__=='__main__':
    unittest.main()
