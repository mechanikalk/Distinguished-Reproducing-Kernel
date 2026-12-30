"""Check the replay graph and the exact statements on the two branches."""
from fractions import Fraction
import gzip
import json
import unittest

import check_silence as a


class SilenceChecks(unittest.TestCase):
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
                key=self.ns+'silence_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'silence_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'EchoContact','CrossReading','ContactPath','KeepsShared'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide'}&set(a.POINT))
        self.assertEqual(len(a.POINT),14)
        self.assertEqual(len(a.REQUIRES),52)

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
        key=self.ns+'corner_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])


    def test_layers(self):
        for name,forbidden in {
            'determined':{'diag_unique','diag_value','silence_perp','silence_rows','silence_frame','silence_supply'},
            'rows':{'diag_unique','diag_value','silence_perp','silence_exact','silence_polar','silence_second'},
            'separate':{'diag_unique','silence_perp','silence_unique','silence_determined','silence_supply'},
            'second':{'diag_total','diag_add','corner_left','corner_right','PathTurn','LocalStep','Slide','AxisSum',
                       'diag_agreement','silence_frame','corner_iff','corner_classify'},
            'mutual':{'LocalStep','PathTurn','silence_exact','silence_recover','silence_supply','hs_pair_order'},
            'supply':{'LocalStep','PathTurn','rax_solution','silence_exact','silence_recover','silence_mutual',
                      'corner_inputs','diag_laws','diag_inputs','normalize_four'},
            'inputs':{'diag_line','diag_order','diag_laws','diag_needed','echo_queries','rax_solution',
                      'hs_perp_motion','shared_motion','hs_member','early_order','silence_needed','hs_direct_datum'},
            'classify':{'silence_example','normalize_four','hs_direct_datum'},
            'select':{'silence_example','hs_direct_datum','normalize_four','normalize_five','normalize_nine'},
            'example':{'silence_select','silence_inputs','silence_classify','silence_criterion','silence_exists'}
        }.items():
            seen=set()
            todo=[self.ns+'silence_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&forbidden,name)

    def test_identical_common_tests(self):
        # Source comparison supplements the check on actual Lean expressions.
        def stmt(mod,key):
            src=(a.HERE/('RHSilence'+mod+'.lean')).read_text()
            return src.split('theorem silence_'+key+' ',1)[1].split(' := by',1)[0]
        common=stmt('Inputs','mutual').split('(h : ',1)[1].split(') :\n',1)[0]
        split=stmt('Needed','classify').split('(h : ',1)[1].split(') :\n',1)[0]
        self.assertEqual(split,common)
        self.assertIn('('+common+') ∧',stmt('Needed','example'))
        positive=stmt('Recovery','inputs').split('(h : ',1)[1].split(') :\n',1)[0]
        miss='    (¬ ∀ x y, Q x y → Q x x) ∧\n'
        self.assertEqual(positive.count(miss),1)
        self.assertEqual(positive.replace(miss,''),common)
        self.assertIn(positive,stmt('Criterion','criterion'))
        self.assertIn(positive,stmt('Needed','needed'))
        self.assertIn('∀ d, Q d e → Q d f →',common)
        self.assertIn('∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a',common)
        for phrase in ('∃ c','∃ o','∃ d','PathTurn','LocalStep','LocalAnchor','Q d d','Origin','Q f f','Contact.Row Q i j','∃ u,'):
            self.assertNotIn(phrase,common)

        mutual=stmt('Inputs','supply').split('(h : ',1)[1].split(') :\n',1)[0]
        self.assertIn(mutual,stmt('Inputs','mutual'))
        self.assertIn('Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t',mutual)
        self.assertNotIn('Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t',common)
        for text in (common,mutual):
            self.assertIn('Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t',text)
            self.assertNotIn('Q f f',text)
            self.assertEqual(text.count('Contact.Row'),1)
            self.assertIn('ContactPath Q e b a v → Contact.Row Q u v',text)
        self.assertIn('CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b',common)
        self.assertIn('CrossReading Q e f k e a b → CrossReading Q e f d e a b',mutual)

    def test_no_second_unit_or_row_premise(self):
        for name in ('separate','rows','unique','determined','polar','supply','frame','mutual'):
            key=self.ns+'silence_'+name
            binders=[b[0] for b in self.args[key][1] if b[1]]
            self.assertFalse({'both','ff'}&set(binders))
        for name in ('second','laws','square','live','opposite'):
            key=self.ns+'silence_'+name
            self.assertNotIn('ff',[b[0] for b in self.args[key][1] if b[1]])

    def test_represented_input_restriction(self):
        # Exhaust every input of the four rows, with and without aliases.
        from itertools import product
        for names in (range(4),range(8)):
            o,e,f,d=range(4)
            row={x:{y for y in names if x&y&3} for x in names}
            A={k:{x for x in names if row[x]==row[k] or not row[x]&row[k]} for k in names}
            def same(k,x,y):
                return row[x]&A[k]==row[y]&A[k]
            def represented(k,b):
                return any(same(k,t,b) for t in A[f])
            def read(k,b,c):
                return any(same(k,t,b) and same(e,x,e) and same(f,x,t) and same(k,x,c)
                           for t,x in product(A[f],names))
            self.assertEqual(A[f],{x for x in names if not row[x]&A[e]})
            for k,b,c in product(row[e],A[e],A[e]):
                self.assertEqual(read(k,b,c),represented(k,b) and read(d,b,c))
            self.assertTrue(read(d,e,e))
            self.assertFalse(represented(e,e))
            self.assertFalse(read(e,e,e))
            self.assertTrue(represented(e,o))

    def test_missing_branch(self):
        for key in ('mutual','supply','second','classify','example','exists'):
            rs=self.rows.copy()
            del rs[self.ns+'silence_'+key]
            with self.assertRaisesRegex(ValueError,'missing or extra'):
                self.check_graph(rows=rs)


class LabelExample(unittest.TestCase):
    @staticmethod
    def entry(i,j):
        # Test the real rational part of the tree construction.
        if isinstance(j,tuple):
            left,right,r=j
            if i==left:
                return r if left else Fraction(1)
            if i==right:
                return Fraction(1) if left else 1/r
        if isinstance(i,tuple) and j in i[:2]:
            return LabelExample.entry(j,i)
        return Fraction(1)

    def test_label_ratios(self):
        labels=[0,1,(0,1,Fraction(3)),(1,0,Fraction(-1))]
        for i in labels:
            for j in labels:
                if i==j:
                    continue
                for r in map(Fraction,[2,-1,Fraction(3,7)]):
                    node=(i,j,r)
                    self.assertEqual(self.entry(node,node),1)
                    self.assertEqual(self.entry(node,0),1)
                    self.assertEqual(self.entry(i,node)/self.entry(j,node),r)
                    self.assertEqual(self.entry(node,i),self.entry(i,node))
                    self.assertEqual(self.entry(node,j),self.entry(j,node))

    def test_identical_coordinates_different_rows(self):
        self.assertEqual(self.entry(0,0),self.entry(1,0))
        self.assertNotEqual(self.entry(0,(1,0,Fraction(2))),self.entry(1,(1,0,Fraction(2))))
        # A common contact for points (0,b,i) and (0,c,j).
        for i,j in ((0,1),(1,0),(1,(0,1,Fraction(3)))):
            for b,c in ((2,3),(3,-2),(-5,-5)):
                l=(i,j,Fraction(c,b))
                t=1/(b*self.entry(i,l))
                self.assertEqual(b*t*self.entry(i,l),1)
                self.assertEqual(c*t*self.entry(j,l),1)


if __name__=='__main__':
    unittest.main()
