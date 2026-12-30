"""Check the replay graph and evaluate selected geometric examples independently."""
import gzip
from itertools import product
import json
from fractions import Fraction as F
import unittest

import check_diagonal as a


class DiagonalChecks(unittest.TestCase):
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

    def check_graph(self,rows=None,args=None,groups=None):
        a.inventory(self.ns,self.loc,self.old,self.earlier,
            list((rows if rows is not None else self.rows).values()),
            list((args if args is not None else self.args).values()),
            self.groups if groups is None else groups,self.extra)

    def test_clean(self):
        self.check_graph()

    def test_proof_inputs(self):
        for name in a.REQUIRES:
            with self.subTest(name=name):
                args=self.args.copy()
                key=self.ns+'diag_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'diag_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'EchoContact','CrossReading','ContactPath','KeepsShared'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide'}&set(a.POINT))
        self.assertEqual(len(a.POINT),14)
        self.assertEqual(len(a.REQUIRES),51)

    def test_hidden_premises(self):
        for item in ('LocalStep','LocalAnchor','PathTurn','TestAt','TurnAt','Slide','Normalizes',
                     'hs_perp_motion','rax_solution','diag_exists','diag_order','diag_whole'):
            with self.subTest(item=item):
                rs=self.rows.copy()
                k=self.ns+'CrossReading'
                rs[k]=list(rs[k])
                rs[k][3]=rs[k][3]+[self.ns+item]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rs)

    def test_reading_uses_only_directions(self):
        for item in ('ContactPath','EchoContact','CrossReading','PathLevel','PathMatch'):
            rs=self.rows.copy()
            k=self.ns+'CrossReading'
            rs[k]=list(rs[k])
            rs[k][3]=rs[k][3]+[self.ns+item]
            with self.assertRaisesRegex(ValueError,'cross reading'):
                self.check_graph(rows=rs)

    def test_previous_result_unchanged(self):
        rs=self.rows.copy()
        key=self.ns+'echo_step'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])

    def test_layers(self):
        for name,forbidden in {
            'total':{'PathTurn','LocalStep','diag_sum','Slide','AxisSum'},
            'unique':{'PathTurn','LocalStep','diag_sum','Slide','AxisSum'},
            'products':{'PathTurn','LocalStep','diag_order','early_order'},
            'agreement':{'PathTurn','diag_order','diag_inputs','diag_needed','diag_reflect','hs_perp_motion'},
            'reflect':{'PathTurn','diag_order','diag_inputs','diag_needed','hs_perp_motion'},
            'slide':{'PathTurn','diag_turn','hs_perp_motion','diag_order','early_order'},
            'order':{'diag_turn','diag_first','early_order','hs_perp_motion'},
            'add':{'diag_order','diag_first','PathTurn','hs_perp_motion'},
            'sum':{'PathTurn','diag_order','diag_turn','diag_inputs','rax_solution','hs_perp_motion'},
            'turn':{'diag_line','diag_order','diag_inputs','diag_needed','hs_perp_motion','shared_motion'},
            'inputs':{'diag_line','diag_order','diag_laws','diag_needed','echo_queries','rax_solution',
                      'hs_perp_motion','shared_motion','hs_member','early_order','hs_direct_datum'},
            'select':{'hs_direct_datum','normalize_four','normalize_five','normalize_nine'}
        }.items():
            seen=set()
            todo=[self.ns+'diag_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&forbidden,name)


class Examples(unittest.TestCase):
    def test_corner_is_missing(self):
        # Contact is nonempty intersection of two subsets. The first
        # mark and the second mark test the two bits independently.
        X=range(4)
        o,e,f,d=X
        row=[{i for i in X if i&k} for k in X]
        A=[{i for i in X if row[i]==row[k] or not row[i]&row[k]} for k in X]
        def same(k,x,y):
            return row[x]&A[k]==row[y]&A[k]
        def cross(k,a,b,c):
            return {a,b,c}<=A[e] and any(same(k,t,b) and same(e,x,a) and
                same(f,x,t) and same(k,x,c) for t,x in product(A[f],X))
        self.assertEqual(row[e]&row[f],{d})
        self.assertTrue(all(x==y or not (same(e,x,y) and same(f,x,y)) for x,y in product(X,repeat=2)))
        self.assertTrue(all(cross(d,a,b,c)==(c==(a|b)) for a,b,c in product(A[e],repeat=3)))
        self.assertTrue(all(not cross(k,e,b,c) or cross(d,e,b,c)
            for k in row[e] for b,c in product(A[e],repeat=2)))
        self.assertTrue(all(not (cross(d,a,b,c) and cross(d,e,a,u) and cross(d,e,c,v))
            or cross(d,u,b,v) for a,b,c,u,v in product(A[e],repeat=5)))
        self.assertFalse(any(not row[c]&A[d] for c in row[e]))

    def test_axis_failure(self):
        # Exact real and imaginary pairs. No floating-point calculations.
        def g(x):
            (a,b),(c,d)=x
            q=a*a+b*b+c*c+d*d
            return F(4*(b*c-a*d)**2,q*q) if q else F(0)
        def B(x,y):
            re=sum(a*c+b*d for (a,b),(c,d) in zip(x,y))
            im=sum(b*c-a*d for (a,b),(c,d) in zip(x,y))
            self.assertEqual(im,0)
            return re*(1+g(x)*g(y))
        O,I,J=(0,0),(1,0),(0,1)
        x,a,k,v=(O,J),(I,O),(I,J),((2,0),O)
        self.assertEqual(g((I,I)),0)
        self.assertEqual([B(w,k) for w in (x,a,k,v)],[1,1,4,2])
        half=tuple((F(r,2),F(s,2)) for r,s in k)
        self.assertEqual((B(k,half),B(v,half)),(2,1))

    def test_diagonal_failure(self):
        def value(a,b):
            return (a+b)*(1+F(2*abs(a*b),(abs(a)+abs(b))**2)) if a or b else 0
        def step(a,b):
            return value(1,a), b
        x,a=(1,-1),(0,0)
        self.assertEqual(value(*x),value(*a))
        self.assertEqual((value(*step(*x)),value(*step(*a))),(F(11,4),1))


if __name__=='__main__':
    unittest.main()
