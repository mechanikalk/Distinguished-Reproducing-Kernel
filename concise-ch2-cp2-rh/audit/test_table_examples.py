"""Direct finite evaluations on separating symmetric tables. No floating point."""
from itertools import product
from functools import lru_cache
import unittest
from test_reread_examples import check, directions, nineteen, clique_extension, point
from test_finish_examples import turns, outputs


def evaluate(rows,e):
    pts=range(len(rows))
    axes=directions(rows)
    old,pairs,*_=check(rows,e)
    live=[k for k in pts if rows[k]]
    cells=list(product(pts,repeat=2))
    sig={(x,y):tuple(y in rows[H[x]] for H,_ in pairs) for x,y in cells}

    @lru_cache(None)
    def labels(k,x,y):
        return {a for a in axes[k] if sig[x,y]==sig[k,a]}

    @lru_cache(None)
    def raw(k,x,y):
        return {a for a in labels(k,x,y) if not rows[a] or any(sig[x,y])}

    def returned(k,x,y):
        return any(((x in rows[y])==(e in raw(e,v,u))) and
                   all(labels(k,H[x],G[y])==raw(k,v,u) for H,G in pairs)
                   for u in pts if u in raw(k,k,u) for v in raw(k,u,k))

    def agree(k,x,y):
        return rows[x]&axes[k]==rows[y]&axes[k]

    def failure():
        for f in live:
            if axes[e]&rows[f]:
                continue
            same={t:[p for p in pts if agree(f,t,p)] for t in pts}
            for d,k in product(rows[e],repeat=2):
                for x in pts:
                    for t in pts:
                        if sig[d,t]!=sig[e,x]:
                            continue
                        for s in pts:
                            if not agree(e,t,s) or sig[d,s]!=sig[k,x]:
                                continue
                            for p,q in product(same[t],same[s]):
                                if not agree(e,p,q):
                                    continue
                                for y in same[x]:
                                    if (sig[d,p]==sig[e,y])!=(sig[d,q]==sig[k,y]):
                                        return f,d,k,t,p,s,q,x,y
        return None

    back=all(returned(k,x,y) for k in set(live)|{e} for x,y in cells)
    shared=all(any(len(rows[k])<len(rows) and agree(k,x,y) for k in live) for x,y in cells)
    witness=failure()
    return old,(back,shared,witness is None),witness


class TableExamples(unittest.TestCase):
    def compare(self,rows,e):
        old,tests,witness=evaluate(rows,e)
        self.assertEqual(all(old[:4]),tests[0])
        self.assertEqual(all(old),all(tests))
        return tests,witness

    def test_disjointness(self):
        rows=[set(),{1,2,3},{1,2,3,4},{1,2,3,5},{2,4,5},{3,4,5}]
        self.assertEqual(self.compare(rows,1)[0],(True,True,False))

    def test_composition(self):
        self.assertEqual(self.compare(nineteen(),1)[0],(True,True,False))

    def test_recognition_without_motion(self):
        rows=nineteen()
        e=1
        self.assertEqual(point(rows),[{k for k,s in enumerate(rows) if r==s} for r in rows])
        marks=[f for f,r in enumerate(rows) if f in r]
        self.assertEqual(marks,[1,4,7,10,13,16])
        for f in marks:
            self.assertFalse(all(turns(rows,e,f)))
        # Check every LocalStep witness at the only perpendicular mark.
        self.assertEqual([f for f in marks if not rows[f]&directions(rows)[e]],[4])
        self.assertEqual(rows[e]&rows[4],{7})
        result=outputs(rows,e,4,7)
        self.assertTrue(all(result))
        self.assertEqual(result[3],{0,2})
        self.assertIn(3,directions(rows)[e])
        self.assertNotEqual(rows[0]&directions(rows)[e],rows[2]&directions(rows)[e])

    def test_reciprocity(self):
        rows=[set(),{1,2,3},{1,2,4},{1,3,5},{2,5},{3,4}]
        self.assertEqual(self.compare(rows,1)[0],(False,True,True))

    def test_common_reading(self):
        rows=[r&set(range(10)) for r in clique_extension()[:10]]
        self.assertEqual(self.compare(rows,1)[0],(True,False,True))

    def test_missing_root(self):
        pts=list(product(range(3),repeat=2))
        rows=[{j for j,(c,d) in enumerate(pts) if (a*c+b*d)%3==1} for a,b in pts]
        self.assertFalse(self.compare(rows,3)[0][0])

    def test_isotropic(self):
        def mul(a,b):
            return 0 if not (a and b) else (a+b-2)%3+1
        pts=list(product(range(4),repeat=2))
        rows=[{j for j,(c,d) in enumerate(pts) if (mul(a,c)^mul(b,d))==1} for a,b in pts]
        self.assertFalse(self.compare(rows,4)[0][0])


if __name__=='__main__':
    unittest.main()
