"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_report as a


class ReportChecks(unittest.TestCase):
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
                key=self.ns+'report_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'report_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'KeepsShared','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),13)
        self.assertEqual(len(a.REQUIRES),45)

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
        key=self.ns+'sample_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',7),('inputs',7),('recover',7),('select',11),('joint',11)]:
            self.assertEqual(sum(t.startswith('report_'+name+'\t') for t in lines),size)
        key=self.ns+'report_inputs'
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
            'unique':{'sample_normal','report_resolve','LocalStep','CrossReading','PathTurn'},
            'build':{'Normalizes','sample_symmetric','report_resolve','LocalStep','CrossReading','report_null'},
            'boundary':{'CrossReading','report_resolve','Normalizes','report_build','report_null'},
            'null':{'report_direction','report_resolve','LocalStep','Normalizes','CrossReading'},
            'recover':{'report_back','report_inputs','normalize_criterion','sample_inputs','report_select'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'band_completion':{'hs_direct_datum','silence_example','live_six'},
            'joint':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'report_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHReport'+mod+'.lean')).read_text()
            return src.split('theorem report_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','back'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertIn('Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x)',rule)
        self.assertNotIn('∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)',rule)
        self.assertIn('¬ ∃ i, Q k i ∧ Q y i',rule)
        self.assertIn('∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k',rule)
        self.assertIn('ContactPath Q e b u e →',rule)
        self.assertIn('ContactPath Q e a w z → Q z e',rule)
        self.assertIn('Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k',rule)
        self.assertIn('(∃ t, Contact.A Q k t ∧ Q x t) ∨',rule)
        self.assertIn('∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o',rule)
        self.assertIn('∀ x y, Q x y → Q y x',rule)
        self.assertIn('(∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)',rule)
        self.assertEqual(rule.count('ContactPath'),7)
        self.assertEqual(rule.count('Contact.Agree'),3)
        self.assertIn('CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v',rule)
        self.assertIn('(h : '+rule+')',stmt('Criterion','recover'))
        self.assertIn('∀ f d,',rule)
        self.assertEqual(rule.count('CrossReading'),4)
        for term in ('∃ f','∃ d','Q f f','Q d d','Origin','ReturnedCell','ExactChange','PathMatch','EchoContact','LocalStep','PathTurn',
                     'hs_pair_order','∀ a b, ¬ Contact.A','∀ k x, ∃ a','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)

    def test_independent_profiles(self):
        for name in ('direction','unique','build','null','inputs','select','exists','boundary','packets','joint'):
            rs=self.rows.copy()
            key=self.ns+'report_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_membership(self):
        src=(a.HERE/'RHReportJoint.lean').read_text()
        self.assertIn('hs_member K L (∃ o, Origin Q o',src)
        self.assertIn('∀ q b s, PacketRoot Q e o (Gaussian Q e o i) K L q b s →',src)
        self.assertIn('ZRational Q e o u →',src)
        self.assertIn('∀ s, (Critical Q e o s ↔',src)
        self.assertIn('∀ p, S p → report_fiber Q e o l p) → (∃ p, S p) →',src)
        self.assertIn('report_band_closed Q e o (report_completion Q e o S)',src)

    def test_blank_and_double_negation(self):
        src=(a.HERE/'RHReportBoundary.lean').read_text()
        stmt=src.split('theorem report_boundary ',1)[1].split(' := by',1)[0]
        self.assertIn('Q k t → ¬ ¬ (∃ v,',stmt)
        self.assertIn('∧ ¬ ¬ (∃ o, ∀ t, ¬ Q o t)',stmt)
        self.assertNotIn('∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree',stmt)
        self.assertEqual(a.REQUIRES['iff'],'sym gap resolve')
        self.assertEqual(a.REQUIRES['fixed'],'resolve')
        self.assertEqual(a.REQUIRES['recognize'],'read')

    def test_definitions(self):
        self.assertEqual(a.POINT,a.prior.POINT)
        self.assertEqual(len(a.DEFS),5)
        for name in a.DEFS:
            self.assertEqual(self.loc[self.ns+name][0],'report/RHReportBand')
        for helper in a.MATCHES:
            rows=self.rows.copy()
            del rows[self.ns+helper]
            with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
                self.check_graph(rows=rows)

    def test_historical(self):
        new,scope,links=a.historical(self.ns,self.args)
        self.assertEqual((scope['mapped'],scope['unmapped']),(175,23))
        self.assertEqual(scope['new_items'],{'282':'partial','287':'internal','300':'internal'})
        self.assertEqual(len(links.splitlines()),4)
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        old=(a.prior.OUT/'claims.tsv').read_text().splitlines()
        self.assertEqual(len(new.decode().splitlines()),len(old))
        for i,j in zip(old,new.decode().splitlines()):
            before,after=i.split('\t'),j.split('\t')
            self.assertEqual(before[:-2],after[:-3])
            self.assertEqual(before[-1],after[-1])
            if before[0] not in scope['new_items']:
                self.assertEqual(before[-2],after[-2])
        args=self.args.copy()
        del args[self.ns+'report_gaussian']
        with self.assertRaisesRegex(ValueError,'missing internal theorem'):
            a.historical(self.ns,args)


if __name__=='__main__':
    unittest.main()
