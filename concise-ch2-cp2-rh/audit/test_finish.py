"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_finish as a


class FinishChecks(unittest.TestCase):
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
                key=self.ns+'finish_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'finish_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'SharedContact','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),12)
        self.assertEqual(len(a.REQUIRES),31)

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
        key=self.ns+'reread_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('name',7),('tag',7),('weak',7),('small',10),('step',9),
                          ('translation',9),('normal',9),('supply',9),('frame',9),('inputs',9),
                          ('boundary',9),('select',15)]:
            self.assertEqual(sum(t.startswith('finish_'+name+'\t') for t in lines),size)
        key=self.ns+'finish_inputs'
        args=self.args.copy()
        n,bs,tail=args[key]
        args[key]=[n,[[v,p,head,ds+[self.ns+'PathLevel'] if p else ds] for v,p,head,ds in bs],tail]
        with self.assertRaisesRegex(ValueError,'changed comparison definitions inputs'):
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
            'anchor':{'LocalStep','Normalizes','hs_pair_order','diag_turn','echo_step','finish_compare'},
            'step':{'finish_translation','finish_complete','single_fix','single_double','hs_pair_order',
                    'PathTurn','Normalizes','reread_paths','finish_frame','rax_solution','ContactPath'},
            'normal':{'hs_pair_order','finish_frame','reread_inputs','rax_solution'},
            'translation':{'hs_pair_order','PathTurn','Normalizes','reread_inputs','rax_solution'},
            'supply':{'PathTurn','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'reread_inputs','weave_inputs','pivot_inputs','diag_inputs','corner_inputs','live_inputs',
                      'hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'finish_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHFinish'+mod+'.lean')).read_text()
            return src.split('theorem finish_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','necessary'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        expected="""(∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q"""
        self.assertEqual(rule,expected)
        for term in ('CrossReading','ContactPath','PathTurn','LocalStep','SharedContact','KeepsShared',
                     'Normalizes','Contact.Paired','∃ H','hs_pair_order','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)
        for mod,key in [('Step','step'),('Inputs','normal'),('Criterion','boundary')]:
            self.assertIn("""(h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q)""",stmt(mod,key))
        self.assertIn("""(h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y))""",stmt('Step','translation'))
        self.assertIn("""(h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))""",stmt('Step','small'))
        self.assertIn("""∃ f, Q f f ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
    (∀ x, ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)""",stmt('Inputs','frame'))
        self.assertIn("""∃ f, Q f f ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
    (∀ x, ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)""",stmt('Criterion','boundary'))

    def test_independent_profiles(self):
        for name in a.REQUIRES:
            rs=self.rows.copy()
            key=self.ns+'finish_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_exact_replacement(self):
        src=(a.prior.HERE/'RHRereadCriterion.lean').read_text()
        old=src.split('theorem reread_criterion :',1)[1].split(' :=',1)[0].split(' ↔\n    ',1)[1]
        self.assertIn(') :\n    '+old+' := by',(a.HERE/'RHFinishInputs.lean').read_text())

    def test_marked_input(self):
        text=(a.HERE/'RHFinishCriterion.lean').read_text()
        marked=text.split('theorem finish_marked :',1)[1].split(' ↔\n    ',1)[1].split(' :=\n',1)[0]
        self.assertIn('datum Q ↔ ∃ e, '+marked,text)
        self.assertNotIn('KeepsShared',marked)
        for mod,key in [('Closure','select')]:
            src=(a.HERE/('RHFinish'+mod+'.lean')).read_text()
            self.assertIn('theorem finish_'+key+' (h : '+marked+')',src)
        self.assertIn('('+marked+')',(a.HERE/'RHFinishClosure.lean').read_text().split('theorem finish_exists')[1])

    def test_reading_dependencies(self):
        self.assertEqual(set(self.rows[self.ns+'RawRead'][3]),{'Contact.A','And','Exists','Or',
            'Contact.Match','Contact.Paired','Concise.NativeIncidencePlane.Origin'})
        self.assertEqual(set(self.rows['Contact.Match'][3]),{'Iff','Contact.Paired'})
        self.assertIn('Contact.Motion',self.rows['Contact.Paired'][3])
        self.assertNotIn('RawRead',a.POINT)

    def test_membership(self):
        src=(a.HERE/'RHFinishClosure.lean').read_text()
        rule=(a.HERE/'RHFinishCriterion.lean').read_text().split('theorem finish_criterion :',1)[1]
        rule=rule.split(' ↔\n    ',1)[1].split(' :=',1)[0].replace('Q','T')
        self.assertEqual(src.count('let T := Links '),2)
        self.assertEqual(src.count('('+rule+')'),2)
        self.assertIn('hs_member C B (Concise.ContactInput.datum Q',src)
        self.assertIn('∀ x y z, B x y z ↔ hs_dual C x y z',src)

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
