"""Check the replay graph and the exact statements on the two branches."""
import gzip
import json
import unittest

import check_corner as a


class CornerChecks(unittest.TestCase):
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
                key=self.ns+'corner_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'corner_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'EchoContact','CrossReading','ContactPath','KeepsShared'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide'}&set(a.POINT))
        self.assertEqual(len(a.POINT),14)
        self.assertEqual(len(a.REQUIRES),39)

    def test_hidden_premises(self):
        for item in ('LocalStep','LocalAnchor','PathTurn','TestAt','TurnAt','Slide','Normalizes',
                     'hs_perp_motion','rax_solution','diag_exists','diag_order','diag_whole'):
            with self.subTest(item=item):
                rs=self.rows.copy()
                k=self.ns+'CrossReading'
                rs[k]=list(rs[k])
                rs[k][3]=rs[k][3]+[self.ns+item]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rs,old={**self.old,k:rs[k]})

    def test_reading_uses_only_directions(self):
        for item in ('ContactPath','EchoContact','CrossReading','PathLevel','PathMatch'):
            rs=self.rows.copy()
            k=self.ns+'CrossReading'
            rs[k]=list(rs[k])
            rs[k][3]=rs[k][3]+[self.ns+item]
            with self.assertRaisesRegex(ValueError,'cross reading'):
                self.check_graph(rows=rs,old={**self.old,k:rs[k]})

    def test_previous_result_unchanged(self):
        rs=self.rows.copy()
        key=self.ns+'diag_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])


    def test_layers(self):
        for name,forbidden in {
            'split':{'PathTurn','LocalStep','Slide','AxisSum','diag_agreement','corner_iff','corner_classify'},
            'exclusive':{'PathTurn','LocalStep','diag_predecessor','corner_split','diag_reflect'},
            'alternative':{'LocalStep','PathTurn','corner_inputs','diag_inputs','rax_solution','diag_needed'},
            'cases':{'LocalStep','PathTurn','rax_solution','diag_laws','diag_inputs','normalize_four'},
            'inputs':{'diag_line','diag_order','diag_laws','diag_needed','echo_queries','rax_solution',
                      'hs_perp_motion','shared_motion','hs_member','early_order','corner_needed','hs_direct_datum'},
            'classify':{'corner_example','normalize_four','hs_direct_datum'},
            'select':{'corner_example','hs_direct_datum','normalize_four','normalize_five','normalize_nine'},
            'example':{'corner_select','corner_inputs','corner_classify','corner_criterion','corner_exists'}
        }.items():
            seen=set()
            todo=[self.ns+'corner_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&forbidden,name)

    def test_identical_common_tests(self):
        # Source comparison supplements the check on actual Lean expressions.
        def stmt(mod,key):
            src=(a.HERE/('RHCorner'+mod+'.lean')).read_text()
            return src.split('theorem corner_'+key+' ',1)[1].split(' := by',1)[0]
        common=stmt('Inputs','cases').split('(h : ',1)[1].split(') :\n',1)[0]
        split=stmt('Needed','classify').split('(h : ',1)[1].split(') :\n',1)[0]
        self.assertEqual(split,common)
        self.assertIn('('+common+') ∧',stmt('Example','example'))
        positive=stmt('Inputs','inputs').split('(h : ',1)[1].split(') :\n',1)[0]
        miss='    (¬ ∀ x y, Q x y → Q x x) ∧\n'
        self.assertEqual(positive.count(miss),1)
        self.assertEqual(positive.replace(miss,''),common)
        self.assertIn(positive,stmt('Criterion','criterion'))
        self.assertIn(positive,stmt('Needed','needed'))
        self.assertIn('∀ d, Q d e → Q d f →',common)
        self.assertIn('∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a',common)
        for phrase in ('∃ c','∃ o','∃ d','PathTurn','LocalStep','LocalAnchor','Q d d','Origin'):
            self.assertNotIn(phrase,common)

    def test_missing_branch(self):
        for key in ('cases','classify','example','exists'):
            rs=self.rows.copy()
            del rs[self.ns+'corner_'+key]
            with self.assertRaisesRegex(ValueError,'missing or extra'):
                self.check_graph(rows=rs)


if __name__=='__main__':
    unittest.main()
