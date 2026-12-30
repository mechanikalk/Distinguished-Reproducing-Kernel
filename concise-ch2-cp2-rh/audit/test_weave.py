"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_weave as a


class WeaveChecks(unittest.TestCase):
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
                key=self.ns+'weave_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'weave_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'SharedContact','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),12)
        self.assertEqual(len(a.REQUIRES),53)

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
        key=self.ns+'pivot_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',6),('inputs',6),('recover',6),('prior',6),('difference',6),('roots',6),('multiply',6),('back',6),('square',6),('select',10),('joint',10)]:
            self.assertEqual(sum(t.startswith('weave_'+name+'\t') for t in lines),size)
        key=self.ns+'weave_inputs'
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
            'prior':{'weave_loop','weave_live','weave_unique','weave_difference','weave_roots','pivot_unit'},
            'difference':{'weave_pairs','pivot_unit','pivot_gap','pivot_inputs','Normalizes'},
            'recover':{'pivot_unit','pivot_gap','weave_roots','sample_inputs','report_select','Normalizes'},
            'multiply':{'weave_roots','weave_supply','pivot_unit','pivot_gap','weave_inputs','Normalizes',
                        'LocalStep','PathTurn','hs_member','hs_direct_datum','rax_solution'},
            'roots':{'pivot_unit','pivot_gap','weave_supply','Normalizes','LocalStep','PathTurn','rax_solution'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'joint':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'weave_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHWeave'+mod+'.lean')).read_text()
            return src.split('theorem weave_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','necessary'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertNotIn('Q e e',rule)
        self.assertNotIn('¬ Q x x',rule)
        self.assertIn('∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t',rule)
        self.assertNotIn('∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)',rule)
        self.assertIn('¬ ∃ i, Q e i ∧ Q y i',rule)
        self.assertIn('∃ a, ContactPath Q a e y a)',rule)
        self.assertNotIn('ContactPath Q a k',rule)
        self.assertNotIn('ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v',rule)
        self.assertIn('∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r',rule)
        self.assertNotIn('KeepsShared',rule)
        self.assertNotIn('∀ x, ∃ u, ContactPath',rule)
        self.assertIn('ContactPath Q e b u e →',rule)
        self.assertIn('ContactPath Q e a y v → ContactPath Q y v w z → Q z e',rule)
        self.assertIn('Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k',rule)
        self.assertIn('(∃ t, Contact.A Q k t ∧ Q x t) ∨',rule)
        self.assertIn('∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o',rule)
        self.assertIn('∀ x y, Q x y → Q y x',rule)
        self.assertIn('(∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)',rule)
        self.assertEqual(rule.count('ContactPath'),6)
        self.assertEqual(rule.count('Contact.Agree'),3)
        self.assertIn('CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v',rule)
        step=rule[rule.index('(∀ y s, Q y s'):rule.index('(∀ a b x u w y v z,')]
        for mod,key in [('Order','recover'),('Algebra','multiply'),('Algebra','roots'),('Criterion','square')]:
            self.assertIn('(h : '+rule.replace(step,'')+')',stmt(mod,key))
        self.assertIn('∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y',stmt('Criterion','square'))
        self.assertIn('∀ f d,',rule)
        self.assertEqual(rule.count('CrossReading'),4)
        for term in ('∃ f','∃ d','Q f f','Q d d','Origin','ReturnedCell','ExactChange','PathMatch','EchoContact','LocalStep','PathTurn',
                     'hs_pair_order','∀ a b, ¬ Contact.A','∀ k x, ∃ a','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)

    def test_independent_profiles(self):
        for name in a.REQUIRES:
            rs=self.rows.copy()
            key=self.ns+'weave_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_exact_replacement(self):
        def normalized(root,tag):
            src=(root/('RH'+tag+'Criterion.lean')).read_text()
            thm=src.split('theorem '+tag.lower()+'_criterion :',1)[1].split(' :=',1)[0]
            return thm.split(' ↔\n    ',1)[1]

        old=normalized(a.prior.HERE,'Pivot')
        unit="""∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v"""
        exchange="""∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e"""
        self.assertEqual(old.count(unit),1)
        self.assertEqual(old.count(exchange),1)
        new=old.replace(unit,"""∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a""").replace(exchange,"""∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e""")
        self.assertEqual(new,normalized(a.HERE,'Weave'))

    def test_marked_input(self):
        text=(a.HERE/'RHWeaveCriterion.lean').read_text()
        marked=text.split('theorem weave_marked :',1)[1].split(' ↔\n    ',1)[1].split(' :=\n',1)[0]
        self.assertIn('datum Q ↔ ∃ e, '+marked,text)
        self.assertNotIn('KeepsShared',marked)
        for mod,key in [('Closure','select'),('Joint','joint')]:
            src=(a.HERE/('RHWeave'+mod+'.lean')).read_text()
            self.assertIn('theorem weave_'+key+' (h : '+marked+')',src)
        self.assertIn('('+marked+')',(a.HERE/'RHWeaveClosure.lean').read_text().split('theorem weave_exists')[1])

    def test_scopes(self):
        src=(a.HERE/'RHWeaveOrder.lean').read_text()
        diff=src.split('theorem weave_difference ',1)[1].split(' := by',1)[0]
        self.assertIn("""∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e""",diff)
        self.assertIn("""∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v""",diff)
        self.assertNotIn('KeepsShared',diff)
        algebra=(a.HERE/'RHWeaveAlgebra.lean').read_text()
        mul=algebra.split('theorem weave_multiply ',1)[1].split(' := by',1)[0]
        self.assertIn("""(∀ a x, Contact.A Q e a → ∃ u, PathMul Q e a x u) ∧
    (∀ a b x y u v, Contact.Row Q a b → Contact.Row Q x y →
      PathMul Q e a x u → PathMul Q e b y v → Contact.Row Q u v) ∧
    (∀ a x y, PathMul Q e a x y → Contact.A Q e x → Contact.A Q e y) ∧
    (∀ x, PathMul Q e e x x) ∧
    (∀ a x, Contact.A Q e a → Origin Q x → PathMul Q e a x x) ∧
    (∀ a b c, Contact.A Q e b → PathMul Q e a b c → PathMul Q e b a c) ∧
    (∀ a b c x y z, PathMul Q e a b c → PathMul Q e b x y → PathMul Q e a y z →
      PathMul Q e c x z) ∧
    ∀ a i, Contact.A Q e a → Q a i → ∃ b, Contact.A Q e b ∧
      PathMul Q e a b e ∧ PathMul Q e b a e ∧ ∀ x u,
      (PathMul Q e a x u ↔ PathMul Q e b u x)""",mul)
        self.assertNotIn('PathAxis',mul)
        self.assertNotIn('Normalizes',mul)
        self.assertNotIn('∃ a, ContactPath Q a e y a',mul)

    def test_membership(self):
        src=(a.HERE/'RHWeaveJoint.lean').read_text()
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
        self.assertEqual(scope['new_items'],{})
        self.assertEqual(len(links.splitlines()),1)
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        old=(a.prior.OUT/'claims.tsv').read_text().splitlines()
        self.assertEqual(len(new.decode().splitlines()),len(old))
        for i,j in zip(old,new.decode().splitlines()):
            before,after=i.split('\t'),j.split('\t')
            self.assertEqual(before[:-2],after[:-3])
            self.assertEqual(before[-1],after[-1])
            if before[0] not in scope['new_items']:
                self.assertEqual(before[-2],after[-2])


if __name__=='__main__':
    unittest.main()
