"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_reread as a


class RereadChecks(unittest.TestCase):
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
                key=self.ns+'reread_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'reread_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'SharedContact','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),12)
        self.assertEqual(len(a.REQUIRES),47)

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
        key=self.ns+'weave_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',10),('inputs',10),('recover',9),('square',7),('axis',7),
                          ('directions',7),('paths',10),('order',7),('transpose',7),
                          ('point',7),('boundary',10),('select',16),('joint',16)]:
            self.assertEqual(sum(t.startswith('reread_'+name+'\t') for t in lines),size)
        key=self.ns+'reread_inputs'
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
            'square':{'reread_axis','reread_orbit','reread_transpose','PointReturn','ContactPath','hs_pair_order'},
            'directions':{'PointReturn','ContactPath','CrossReading','Normalizes','hs_pair_order'},
            'point':{'ContactPath','CrossReading','Normalizes','hs_pair_order','DirectionTests'},
            'recover':{'ContactPath','CrossReading','reread_order','hs_pair_order','Normalizes','recovery_tests'},
            'paths':{'reread_order','reread_exchange','hs_pair_order','weave_roots','Normalizes','pivot_unit'},
            'transpose':{'reread_axis','reread_point','reread_paths','reread_orbit','weave_supply','CrossReading'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'joint':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'reread_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHReread'+mod+'.lean')).read_text()
            return src.split('theorem reread_'+key+' ',1)[1].split(' :=',1)[0]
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
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)"""
        self.assertEqual(rule,expected)
        for term in ('ContactPath','PathTurn','LocalStep','SharedContact','KeepsShared','Normalizes',
                     'Contact.Paired','∃ H','hs_pair_order','∃ K L','rax_solution','RawRead Q e a a'):
            self.assertNotIn(term,rule)
        self.assertIn("""(∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)""",stmt('Paths','paths'))
        self.assertIn("""(∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)""",stmt('Paths','recover'))
        self.assertIn("""(∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)""",stmt('Criterion','boundary'))

    def test_independent_profiles(self):
        for name in a.REQUIRES:
            rs=self.rows.copy()
            key=self.ns+'reread_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_exact_replacement(self):
        src=(a.prior.HERE/'RHWeaveCriterion.lean').read_text()
        old=src.split('theorem weave_criterion :',1)[1].split(' :=',1)[0].split(' ↔\n    ',1)[1]
        inputs=(a.HERE/'RHRereadInputs.lean').read_text()
        self.assertIn(') :\n    '+old+' := by',inputs)
        earlier=(a.recovery.HERE/'RHRecoveryTests.lean').read_text()
        cell="""∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a"""
        self.assertIn('theorem recovery_axis (cells : ('+cell+'))',earlier)
        square=(a.HERE/'RHRereadSquare.lean').read_text()
        self.assertIn('theorem reread_square (cells : '+cell+') :\n    '+"""∀ H G, Contact.Paired Q H G → ∃ A B, Contact.Paired Q A B ∧
      (∀ x u, H x u → ∃ y, A x y ∧ A y u) ∧
      (∀ x u, G x u → ∃ y, B x y ∧ B y u) ∧
      (∀ x y z u, A x y → A y z → H x u → Contact.Row Q z u) ∧
      (∀ x y z u, B x y → B y z → G x u → Contact.Row Q z u)"""+' := by',square)

    def test_marked_input(self):
        text=(a.HERE/'RHRereadCriterion.lean').read_text()
        marked=text.split('theorem reread_marked :',1)[1].split(' ↔\n    ',1)[1].split(' :=\n',1)[0]
        self.assertIn('datum Q ↔ ∃ e, '+marked,text)
        self.assertNotIn('KeepsShared',marked)
        for mod,key in [('Closure','select'),('Joint','joint')]:
            src=(a.HERE/('RHReread'+mod+'.lean')).read_text()
            self.assertIn('theorem reread_'+key+' (h : '+marked+')',src)
        self.assertIn('('+marked+')',(a.HERE/'RHRereadClosure.lean').read_text().split('theorem reread_exists')[1])

    def test_scopes(self):
        src=(a.HERE/'RHRereadReading.lean').read_text()
        self.assertIn("""∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a)""",src)
        self.assertIn("""∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t""",src)
        tr=(a.HERE/'RHRereadTranspose.lean').read_text()
        self.assertIn("""∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)""",tr)
        self.assertIn("""∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)""",tr)
        self.assertIn("""∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)""",tr)
        self.assertIn("""∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)""",(a.HERE/'RHRereadPoint.lean').read_text())

    def test_reading_dependencies(self):
        self.assertEqual(set(self.rows[self.ns+'RawRead'][3]),{'Contact.A','And','Exists','Or',
            'Contact.Match','Contact.Paired','Concise.NativeIncidencePlane.Origin'})
        self.assertEqual(set(self.rows['Contact.Match'][3]),{'Iff','Contact.Paired'})
        self.assertIn('Contact.Motion',self.rows['Contact.Paired'][3])
        self.assertNotIn('RawRead',a.POINT)

    def test_membership(self):
        src=(a.HERE/'RHRereadJoint.lean').read_text()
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
