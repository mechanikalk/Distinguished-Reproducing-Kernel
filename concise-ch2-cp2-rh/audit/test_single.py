"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_single as a


class SingleChecks(unittest.TestCase):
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
                key=self.ns+'single_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'single_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'SharedContact','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),12)
        self.assertEqual(len(a.REQUIRES),45)

    def test_hidden_premises(self):
        for item in ('KeepsShared','LocalStep','LocalAnchor','PathTurn','TestAt','TurnAt','Slide','Normalizes',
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
        key=self.ns+'reach_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',6),('inputs',6),('recover',6),('select',10),('joint',10)]:
            self.assertEqual(sum(t.startswith('single_'+name+'\t') for t in lines),size)
        key=self.ns+'single_inputs'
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
            'same':{'CrossReading','KeepsShared','Normalizes','report_direction','sample_twice'},
            'shared':{'CrossReading','KeepsShared','Normalizes','single_gap','report_null'},
            'missing':{'report_direction','KeepsShared','LocalStep','Normalizes','single_gap'},
            'recover':{'report_back','report_inputs','normalize_criterion','sample_inputs','report_select','KeepsShared'},
            'gap':{'report_inputs','shared_send','sample_twice','single_necessary','Normalizes','report_direction',
                   'reach_flat','reach_transfer','reach_bridge','single_unit','single_blank','CrossReading',
                   'PointReturn','LocalStep','KeepsShared','rax_solution','hs_member'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'phase':{'hs_direct_datum','silence_example','live_six'},
            'joint':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'single_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHSingle'+mod+'.lean')).read_text()
            return src.split('theorem single_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','necessary'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertNotIn('Q e e',rule)
        self.assertNotIn('¬ Q x x',rule)
        self.assertIn('∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t',rule)
        self.assertNotIn('∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)',rule)
        self.assertIn('¬ ∃ i, Q k i ∧ Q y i',rule)
        self.assertIn('∃ a, ContactPath Q a k y a ∧',rule)
        self.assertNotIn('ContactPath Q a k z v',rule)
        self.assertIn('ContactPath Q a k x u → ContactPath Q a k x v →',rule)
        self.assertNotIn('KeepsShared',rule)
        self.assertNotIn('∀ x, ∃ u, ContactPath',rule)
        self.assertIn('ContactPath Q e b u e →',rule)
        self.assertIn('ContactPath Q e a w z → Q z e',rule)
        self.assertIn('Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k',rule)
        self.assertIn('(∃ t, Contact.A Q k t ∧ Q x t) ∨',rule)
        self.assertIn('∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o',rule)
        self.assertIn('∀ x y, Q x y → Q y x',rule)
        self.assertIn('(∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)',rule)
        self.assertEqual(rule.count('ContactPath'),9)
        self.assertEqual(rule.count('Contact.Agree'),3)
        self.assertIn('CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v',rule)
        self.assertIn('(h : '+rule+')',stmt('Inputs','recover'))
        self.assertIn('∀ f d,',rule)
        self.assertEqual(rule.count('CrossReading'),4)
        for term in ('∃ f','∃ d','Q f f','Q d d','Origin','ReturnedCell','ExactChange','PathMatch','EchoContact','LocalStep','PathTurn',
                     'hs_pair_order','∀ a b, ¬ Contact.A','∀ k x, ∃ a','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)

    def test_independent_profiles(self):
        for name in ('same','unique','fix','inverse','test','far','shared','gap','unit','missing','inputs','select','exists','phase','twist','parity','lock','joint'):
            rs=self.rows.copy()
            key=self.ns+'single_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_exact_replacement(self):
        def normalized(root,tag):
            src=(root/('RH'+tag+'Criterion.lean')).read_text()
            thm=src.split('theorem '+tag.lower()+'_criterion :',1)[1].split(' :=',1)[0]
            return thm.split(' ↔\n    ',1)[1]

        old=normalized(a.prior.HERE,'Reach')
        two="""∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j"""
        one="""∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i"""
        diagonal='Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x)'
        split='(∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)'
        self.assertEqual((old.count(diagonal),old.count(two)),(1,1))
        self.assertEqual(old.replace(diagonal,split).replace(two,one),normalized(a.HERE,'Single'))

    def test_marked_input(self):
        text=(a.HERE/'RHSingleCriterion.lean').read_text()
        marked=text.split('theorem single_marked :',1)[1].split(' ↔\n    ',1)[1].split(' :=\n',1)[0]
        self.assertIn('datum Q ↔ ∃ e, '+marked,text)
        self.assertNotIn('KeepsShared',marked)
        for mod,key in [('Closure','select'),('Joint','joint')]:
            src=(a.HERE/('RHSingle'+mod+'.lean')).read_text()
            self.assertIn('theorem single_'+key+' (h : '+marked+')',src)
        self.assertIn('('+marked+')',(a.HERE/'RHSingleClosure.lean').read_text().split('theorem single_exists')[1])

    def test_scopes(self):
        shared=(a.HERE/'RHSingleShared.lean').read_text()
        gap=shared.split('theorem single_gap ',1)[1].split(' := by',1)[0]
        self.assertIn('ContactPath Q a k x u → ContactPath Q a k x v →',gap)
        self.assertEqual(gap.count('ContactPath Q a k z v'),1)
        self.assertNotIn('KeepsShared',gap)
        self.assertNotIn('Contact.Agree Q k x k',gap)
        diagonal=(a.HERE/'RHSingleDiagonal.lean').read_text()
        missing=diagonal.split('theorem single_missing ',1)[1].split(' := by',1)[0]
        self.assertEqual(missing.count('¬ Q x x'),1)
        self.assertTrue(missing.endswith('∃ x y, Q x y ∧ ¬ Q x x'))
        self.assertNotIn('reach_inverse',diagonal)

    def test_membership(self):
        src=(a.HERE/'RHSingleJoint.lean').read_text()
        self.assertIn('hs_member K L (∃ o f, Origin Q o',src)
        self.assertIn('hp_minor Q e o x y d x e ∧ hp_minor Q e o x y y c n',src)
        self.assertIn('rpow_at Q e o n h n ∧ rpow_at Q e o n g e',src)
        self.assertIn('am_mul Q e o r b c ∧ NormAt Q e o c e',src)
        self.assertIn('hs_preserves Q e o sign (hp_action Q e o f F G H)',src)

    def test_definitions(self):
        self.assertEqual(a.prior.POINT,a.POINT)
        self.assertEqual(a.DEFS,[])
        for helper in a.MATCHES:
            rows=self.rows.copy()
            del rows[self.ns+helper]
            with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
                self.check_graph(rows=rows)

    def test_historical(self):
        new,scope,links=a.historical(self.ns,self.args)
        self.assertEqual((scope['mapped'],scope['unmapped']),(182,16))
        self.assertEqual(scope['new_items'],{n:'partial' for n in ('155','156','157')})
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
        del args[self.ns+'single_lock']
        with self.assertRaisesRegex(ValueError,'missing internal theorem'):
            a.historical(self.ns,args)


if __name__=='__main__':
    unittest.main()
