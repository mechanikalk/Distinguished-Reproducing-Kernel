"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_sample as a


class SampleChecks(unittest.TestCase):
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
                key=self.ns+'sample_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'sample_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'KeepsShared','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),13)
        self.assertEqual(len(a.REQUIRES),31)

    def test_hidden_premises(self):
        for item in ('LocalStep','LocalAnchor','PathTurn','TestAt','TurnAt','Slide','Normalizes',
                     'hs_perp_motion','rax_solution','diag_exists','diag_order','diag_whole','EchoContact','ReturnedCell','ExactChange','hs_pair_order'):
            with self.subTest(item=item):
                rs=self.rows.copy()
                k=self.ns+'CrossReading'
                rs[k]=list(rs[k])
                rs[k][3]=rs[k][3]+[self.ns+item]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rs,old={**self.old,k:rs[k]})

    def test_previous_result_unchanged(self):
        rs=self.rows.copy()
        key=self.ns+'live_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',7),('depth',11),('inputs',7),('recover',7),('select',11),('measurements',11)]:
            self.assertEqual(sum(t.startswith('sample_'+name+'\t') for t in lines),size)
        key=self.ns+'sample_inputs'
        args=self.args.copy()
        n,bs,tail=args[key]
        args[key]=[n,[[v,p,head,ds+[self.ns+'PathLevel'] if p else ds] for v,p,head,ds in bs],tail]
        with self.assertRaisesRegex(ValueError,'changed point definitions inputs'):
            a.criterion(self.ns,self.rows,args)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])

    def test_point_definitions(self):
        for key,part,diagnostic in [('KeepsShared','ContactPath','shared test formula'),
                                    ('CrossReading','Contact.Agree','cross reading')]:
            rs=self.rows.copy()
            k=self.ns+key
            rs[k]=list(rs[k])
            q=part if '.' in part else self.ns+part
            rs[k][3]=[d for d in rs[k][3] if d!=q]
            old={**self.old,k:rs[k]} if k in self.old else self.old
            with self.assertRaisesRegex(ValueError,diagnostic):
                self.check_graph(rows=rs,old=old)

    def test_layers(self):
        for name,blocked in {
            'normal':{'ExactChange','PathMatch','ReturnedCell','LocalStep','hs_pair_order','CrossReading'},
            'order':{'CrossReading','exact_upgrade','sample_needed','rax_solution'},
            'positive':{'sample_return','sample_normal','live_inputs','hs_pair_order','rax_solution'},
            'return':{'sample_missed','sample_positive','live_inputs','CrossReading','live_needed'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'depth':{'hs_direct_datum','silence_example','live_six'},
            'measurements':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'sample_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHSample'+mod+'.lean')).read_text()
            return src.split('theorem sample_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','back'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertIn('Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x)',rule)
        self.assertIn('∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)',rule)
        self.assertIn('¬ ∃ i, Q k i ∧ Q y i',rule)
        self.assertIn('∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k',rule)
        self.assertIn('ContactPath Q e b u e →',rule)
        self.assertIn('ContactPath Q e a w z → Q z e',rule)
        self.assertNotIn('Contact.Row',rule)
        self.assertIn('(∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)',rule)
        self.assertEqual(rule.count('ContactPath'),7)
        self.assertEqual(rule.count('Contact.Agree'),2)
        self.assertIn('CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v',rule)
        self.assertIn('(h : '+rule+')',stmt('Criterion','recover'))
        self.assertIn('∀ f d,',rule)
        self.assertEqual(rule.count('CrossReading'),4)
        for term in ('∃ f','∃ d','Q f f','Q d d','Origin','ReturnedCell','ExactChange','PathMatch','EchoContact','LocalStep','PathTurn',
                     'hs_pair_order','∀ a b, ¬ Contact.A','∀ k x, ∃ a','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)

    def test_independent_profiles(self):
        for name in ('cycle','return','order','positive','inputs','select','exists','measurements','depth','missed'):
            rs=self.rows.copy()
            key=self.ns+'sample_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_measurement_statement(self):
        src=(a.HERE/'RHSampleMeasurements.lean').read_text()
        self.assertIn('hs_member (PathCompact Q e) (PathPartner Q e)',src)
        self.assertIn('sign = false → rball Q e o x ∧ rball Q e o y',src)
        for part in ('e x e y u v ↔ u = q ∧ v = t','e y e x u v ↔ u = q ∧ v = t',
                     's = o ↔ SameRow Q x y','c = o ↔ hs_pair Q e o sign e x e y o',
                     't = e ↔ SameRow Q x y'):
            self.assertIn(part,src)

    def test_single_contact(self):
        src=(a.HERE/'RHSampleUnit.lean').read_text()
        order=src.split('theorem sample_order',1)[1].split(' := by',1)[0]
        self.assertIn('hs_pair_order Q ↔ ∀ a b x u w z',order)
        self.assertTrue(order.endswith('→ Q z e'))
        self.assertNotIn('Contact.Row',order)

    def test_negative_only(self):
        src=(a.HERE/'RHSampleMiss.lean').read_text()
        positive=src.split('theorem sample_positive',1)[1].split(' := by',1)[0]
        self.assertIn('Q k i → ¬ Q k w → ∃ v, ReturnedCell Q k w v',positive)
        self.assertIn('Contact.A Q x t',positive)
        self.assertIn('¬ Q x x',positive)
        self.assertFalse(any(n in positive for n in ('Normalizes','hs_pair_order','rax_solution')))
        self.assertIn('(Q k x ∧ Q x k) ∨ (¬ Q k x ∧ ∃ v, ReturnedCell Q k x v)',src)

    def test_no_new_definitions(self):
        self.assertEqual(a.DEFS,[])
        self.assertEqual(set(a.POINT)-set(a.prior.POINT),{'KeepsShared'})
        self.assertFalse(any(k.startswith('sample/') and kind!='theorem'
                             for k,_,kind in self.loc.values()))


if __name__=='__main__':
    unittest.main()
