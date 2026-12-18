"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_live as a


class LiveChecks(unittest.TestCase):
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
                key=self.ns+'live_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'live_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'ReturnedCell','CrossReading','ContactPath','ExactChange'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide'}&set(a.POINT))
        self.assertEqual(len(a.POINT),14)
        self.assertEqual(len(a.REQUIRES),44)

    def test_hidden_premises(self):
        for item in ('LocalStep','LocalAnchor','PathTurn','TestAt','TurnAt','Slide','Normalizes',
                     'hs_perp_motion','rax_solution','diag_exists','diag_order','diag_whole','EchoContact','KeepsShared','hs_pair_order'):
            with self.subTest(item=item):
                rs=self.rows.copy()
                k=self.ns+'CrossReading'
                rs[k]=list(rs[k])
                rs[k][3]=rs[k][3]+[self.ns+item]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rs,old={**self.old,k:rs[k]})

    def test_previous_result_unchanged(self):
        rs=self.rows.copy()
        key=self.ns+'probe_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',9),('depth',12),('inputs',9),('recover',9),('select',12),('measurements',12)]:
            self.assertEqual(sum(t.startswith('live_'+name+'\t') for t in lines),size)
        key=self.ns+'live_inputs'
        args=self.args.copy()
        n,bs,tail=args[key]
        args[key]=[n,[[v,p,head,ds+[self.ns+'PathLevel'] if p else ds] for v,p,head,ds in bs],tail]
        with self.assertRaisesRegex(ValueError,'changed point definitions inputs'):
            a.criterion(self.ns,self.rows,args)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])

    def test_point_definitions(self):
        for key,part,diagnostic in [('ReturnedCell','ExactChange','cell formula'),
                                    ('ExactChange','PathMatch','change formula'),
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
            'start':{'CrossReading','diag_products','live_supply','live_needed','live_inputs','probe_local'},
            'opposite':{'live_contacts','probe_join','probe_test','live_direction','live_inputs','rax_solution'},
            'test':{'probe_local','live_joint','live_inputs','live_direction','live_contacts','silence_separate'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'depth':{'hs_direct_datum','silence_example','live_six'},
            'measurements':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'live_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHLive'+mod+'.lean')).read_text()
            return src.split('theorem live_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','needed'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertIn('Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x)',rule)
        self.assertIn('∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v',rule)
        self.assertNotIn('Contact.Row',rule)
        self.assertIn('(∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)',rule)
        self.assertEqual(rule.count('ReturnedCell'),1)
        self.assertEqual(rule.count('Contact.Agree'),1)
        self.assertIn('CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v',rule)
        self.assertIn('(h : '+rule+')',stmt('Criterion','recover'))
        self.assertIn('∀ f d,',rule)
        self.assertEqual(rule.count('CrossReading'),4)
        for term in ('∃ f','∃ d','Q f f','Q d d','Origin','ContactPath','EchoContact','LocalStep','PathTurn',
                     'hs_pair_order','∀ a b, ¬ Contact.A','∀ k x, ∃ a','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)

    def test_independent_profiles(self):
        for name in ('opposite','cancel','test','direction','inputs','select','exists','measurements','depth','six'):
            rs=self.rows.copy()
            key=self.ns+'live_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_measurement_statement(self):
        src=(a.HERE/'RHLiveMeasurements.lean').read_text()
        self.assertIn('hs_member (PathCompact Q e) (PathPartner Q e)',src)
        self.assertIn('sign = false → rball Q e o x ∧ rball Q e o y',src)
        for part in ('e x e y u v ↔ u = q ∧ v = t','e y e x u v ↔ u = q ∧ v = t',
                     's = o ↔ SameRow Q x y','c = o ↔ hs_pair Q e o sign e x e y o',
                     't = e ↔ SameRow Q x y'):
            self.assertIn(part,src)

    def test_radial_comparison(self):
        _,scope,links=a.radial_comparison(self.ns,self.args)
        self.assertEqual(scope['new_items'],{'293':'partial','294':'partial'})
        self.assertIn('live_depth_contrast',links.decode())
        for label in ('depth_contrast','depth_product','depth_assoc','depth'):
            bs=self.args.copy()
            del bs[self.ns+'live_'+label]
            with self.assertRaisesRegex(ValueError,'missing radial theorem'):
                a.radial_comparison(self.ns,bs)

    def test_no_new_definitions(self):
        self.assertEqual(a.DEFS,[])
        self.assertEqual(a.POINT,a.prior.POINT)
        self.assertFalse(any(k.startswith('live/') and kind!='theorem'
                             for k,_,kind in self.loc.values()))


if __name__=='__main__':
    unittest.main()
