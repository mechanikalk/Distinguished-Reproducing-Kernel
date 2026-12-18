"""Check the replay graph and the exact statements on the new local criterion."""
import gzip
import json
import unittest

import check_reach as a


class ReachChecks(unittest.TestCase):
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
                key=self.ns+'reach_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'reach_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'SharedContact','CrossReading','ContactPath'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide','ReturnedCell','ExactChange'}&set(a.POINT))
        self.assertEqual(len(a.POINT),12)
        self.assertEqual(len(a.REQUIRES),46)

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
        key=self.ns+'report_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('supply',6),('inputs',6),('recover',6),('select',10),('joint',10)]:
            self.assertEqual(sum(t.startswith('reach_'+name+'\t') for t in lines),size)
        key=self.ns+'reach_inputs'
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
            'total':{'CrossReading','KeepsShared','Normalizes','reach_gap','report_null'},
            'bridge':{'report_direction','KeepsShared','LocalStep','Normalizes','reach_gap'},
            'recover':{'report_back','report_inputs','normalize_criterion','sample_inputs','report_select','KeepsShared'},
            'gap':{'report_inputs','shared_send','sample_twice','reach_necessary','Normalizes','report_direction'},
            'supply':{'LocalStep','PathTurn','exact_equalize','probe_supply','probe_criterion','probe_local',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'probe_criterion','probe_inputs','probe_local','probe_needed','probe_geometry','exact_two',
                      'exact_geometry','exact_assoc','hs_member','rax_solution','exact_four','live_six','hs_direct_datum'},
            'degree':{'hs_direct_datum','silence_example','live_six'},
            'joint':{'hs_direct_datum','silence_example','exact_four'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'reach_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHReach'+mod+'.lean')).read_text()
            return src.split('theorem reach_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Inputs','necessary'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertIn('Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x)',rule)
        self.assertNotIn('∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)',rule)
        self.assertIn('¬ ∃ i, Q k i ∧ Q y i',rule)
        self.assertIn('∃ a, ContactPath Q a k y a ∧',rule)
        self.assertIn('Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →',rule)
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
        for name in ('same','unique','fix','inverse','total','bridge','gap','inputs','select','exists','degree','minors','dual','joint'):
            rs=self.rows.copy()
            key=self.ns+'reach_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


    def test_exact_deletion(self):
        # The entire normalized criterion must be identical after
        # inlining the remaining conjunct and alpha-renaming its variables.
        def condition(folder,layer):
            text=(folder/('RH'+layer+'Criterion.lean')).read_text()
            return text.split('theorem '+layer.lower()+'_criterion :',1)[1].split(' :=',1)[0]
        before=condition(a.prior.HERE,'Report')
        after=condition(a.HERE,'Reach')
        shared=(a.shared.HERE/'RHSharedTests.lean').read_text().split('def KeepsShared ',1)[1]
        formula=shared.split(' :=\n',1)[1].split('\n\n',1)[0]
        total,keep=formula.split(' ∧\n',1)
        self.assertEqual(total.strip(),'(∀ x, ∃ u, ContactPath Q e a x u)')
        import re
        rename=dict(e='a',a='k',y='z',t='i',s='j',k='l')
        keep=re.sub(r'\b[a-z]\b',lambda m:rename.get(m[0],m[0]),keep)
        self.assertEqual(before.replace('KeepsShared Q a k',keep).split(),after.split())
        self.assertEqual(before.count('KeepsShared Q a k'),1)

    def test_marked_input(self):
        text=(a.HERE/'RHReachCriterion.lean').read_text()
        marked=text.split('theorem reach_marked :',1)[1].split(' ↔\n    ',1)[1].split(' :=\n',1)[0]
        self.assertIn('datum Q ↔ ∃ e, '+marked,text)
        self.assertNotIn('KeepsShared',marked)
        for mod,key in [('Closure','select'),('Joint','joint')]:
            src=(a.HERE/('RHReach'+mod+'.lean')).read_text()
            self.assertIn('theorem reach_'+key+' (h : '+marked+')',src)
        self.assertIn('('+marked+')',(a.HERE/'RHReachClosure.lean').read_text().split('theorem reach_exists')[1])

    def test_total_statement(self):
        text=(a.HERE/'RHReachBridge.lean').read_text()
        total=text.split('theorem reach_total ',1)[1].split(' := by',1)[0]
        self.assertEqual(total.count('ContactPath'),1)
        self.assertTrue(total.endswith('∃ u, ContactPath Q a b x u'))
        self.assertNotIn('KeepsShared',total)
        gap=text.split('theorem reach_gap ',1)[1].split(' := by',1)[0]
        self.assertEqual(gap.count('KeepsShared'),1)
        self.assertTrue(gap.endswith('ContactPath Q a k y a ∧ KeepsShared Q a k'))
        self.assertNotIn('ContactPath Q e a e a',gap)

    def test_membership(self):
        src=(a.HERE/'RHReachJoint.lean').read_text()
        self.assertIn('hs_member K L (∃ o, Origin Q o',src)
        self.assertIn('ZDegree Q e o n T ↔ b = l',src)
        self.assertIn('WeightTrivial Q e o p ↔ WeightTrivial Q e o q',src)
        self.assertEqual(src.count('hp_minor Q'),3)
        self.assertIn('GramCharacteristic Q e o sign A B C h q ↔ RankCubic',src)
        self.assertIn('hp_det Q e o (o,x,u) (y,o,z) (v,t,o) k',src)

    def test_definitions(self):
        self.assertEqual(set(a.prior.POINT)-set(a.POINT),{'KeepsShared'})
        self.assertEqual(a.DEFS,[])
        for helper in a.MATCHES:
            rows=self.rows.copy()
            del rows[self.ns+helper]
            with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
                self.check_graph(rows=rows)

    def test_historical(self):
        new,scope,links=a.historical(self.ns,self.args)
        self.assertEqual((scope['mapped'],scope['unmapped']),(179,19))
        self.assertEqual(scope['new_items'],{n:'partial' for n in ('172','175','189','229')})
        self.assertEqual(len(links.splitlines()),5)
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
        del args[self.ns+'reach_minors']
        with self.assertRaisesRegex(ValueError,'missing internal theorem'):
            a.historical(self.ns,args)


if __name__=='__main__':
    unittest.main()
