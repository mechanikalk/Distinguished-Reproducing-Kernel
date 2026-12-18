"""Exact finite checks of the eight tests, square map and three motions."""
import unittest
from itertools import product

from test_pivot_examples import evaluate
from test_reach_examples import inspect_table
from test_single_examples import clique_extension


def exchange(rows,e,axis,P):
    for a,b in product(axis,repeat=2):
        for x,xu in enumerate(P[e,a]):
            for u in xu:
                if e not in P[e,b][u]:
                    continue
                for w in P[e,b][x]:
                    for y,yv in enumerate(P[e,a]):
                        for v in yv:
                            for z in P[y,v][w]:
                                yield a,b,x,u,w,y,v,z


def motions(rows,e,f,axes,P):
    """LocalStep and PathTurn, including every possible output."""
    pts=range(len(rows))
    def agree(k,x,y):
        return rows[x]&axes[k]==rows[y]&axes[k]
    def step(x,z):
        return agree(f,x,z) and any(
            agree(e,x,a) and agree(d,a,b) and agree(f,b,c) and agree(d,u,c) and agree(e,z,u)
            for d in rows[e]&rows[f] for a in axes[e] for b in axes[f]
            for c in rows[e] for u in axes[e])
    def match(u,q,p,x):
        return all((q in rows[i])==(x in rows[j])
                   for a in pts if a in P[e,a][e] for i in P[e,a][u] for j in P[e,a][p])
    def turn(x,u):
        return not axes[x]&rows[u] and all(match(u,q,p,x) for p in rows[f]
            for q in rows[e] if not axes[p]&rows[q])
    steps=[{z for z in pts if step(x,z)} for x in pts]
    turns=[{u for u in pts if turn(x,u)} for x in pts]
    checks=[(k,x,y) for k,x,y in product(pts,repeat=3) if agree(k,x,y)]
    failures=[(k,x,y,u,v) for k,x,y in checks for u in steps[x] for v in steps[y]
              if not agree(k,u,v)]
    return steps,turns,checks,failures


class SquareTests(unittest.TestCase):
    def setUp(self):
        self.pts=list(product(range(3),repeat=2))
        self.rows=[{j for j,(c,d) in enumerate(self.pts) if (a*c+b*d)%3==1} for a,b in self.pts]
        self.e=self.pts.index((1,0))
        self.y=self.pts.index((2,0))
        self.gaps,self.lost,self.unit,self.axes,self.P=evaluate(self.rows,self.e)

    def test_eight(self):
        tests,*_,triples,checks=inspect_table(self.rows,self.e)
        self.assertTrue(self.gaps and all(tests[2:5]+tests[7:]))
        self.assertEqual((self.lost,triples,checks),(set(),6,378))
        routes=list(exchange(self.rows,self.e,self.axes[self.e],self.P))
        self.assertEqual(len(routes),32)
        self.assertEqual({r[-1] for r in routes},{self.e})
        self.assertIn(self.e,self.rows[self.e])

    def test_action(self):
        P,e=self.P,self.e
        self.assertEqual(self.axes[e],{0,e,self.y})
        def mul(a,x):
            if not self.rows[a]:
                return {u for u,r in enumerate(self.rows) if not r}
            return P[e,a][x] if a in P[e,a][e] else set()
        for a,(s,_) in enumerate(self.pts):
            for x,(r,t) in enumerate(self.pts):
                want={self.pts.index((s*r%3,s*t%3))} if a in self.axes[e] else set()
                self.assertEqual(mul(a,x),want)
                if a in (e,self.y):
                    self.assertEqual(mul(a,next(iter(want))),{x})
        self.assertEqual(set().union(*(mul(a,a) for a in range(9))),{0,e})
        self.assertEqual(self.unit,{self.y:set()})
        self.assertFalse(any(a in P[a,e][self.y] for a in range(9)))
        # Normalizes fails even before checking KeepsShared.
        self.assertFalse(any(a in P[a,v][self.y] for a in range(9)
                             for v in self.axes[a]&self.rows[e]))

    def test_motion(self):
        rows,axes,e=self.rows,self.axes,self.e
        good=set()
        for f,(_,s) in enumerate(self.pts):
            steps,turns,checks,bad=motions(rows,e,f,axes,self.P)
            if f not in rows[f] or not all(steps) or not all(turns) or bad:
                continue
            good.add(f)
            self.assertEqual(steps,[{self.pts.index(((r+1)%3,t))} for r,t in self.pts])
            self.assertEqual(turns,[{self.pts.index((s*t%3,-s*r%3))} for r,t in self.pts])
            self.assertEqual(len(checks),225)
            self.assertEqual(sum(k in rows[e] and y in axes[e] for k,x,y in checks),27)
        self.assertEqual(good,{self.pts.index((0,s)) for s in (1,2)})

    def test_second_unit(self):
        # B((r,t),(v,w)) = rv + 2tw over F5. Every test uses only finite sets.
        points=list(product(range(5),repeat=2))
        ids=range(len(points))
        e=points.index((1,0))
        def B(i,j):
            r,t=points[i]
            v,w=points[j]
            return (r*v+2*t*w)%5
        rows=[{j for j in ids if B(i,j)==1} for i in ids]
        gaps,lost,unit,axes,P=evaluate(rows,e)
        tests,*_,triples,count=inspect_table(rows,e)
        self.assertTrue(gaps and not lost and all(tests[2:5]+tests[7:]))
        self.assertEqual((triples,count),(20,10500))
        paths=list(exchange(rows,e,axes[e],P))
        self.assertEqual((len(paths),{r[-1] for r in paths}),(384,{e}))
        self.assertEqual(unit,{10:set(),15:set(),20:{10,15}})
        self.assertFalse(any(a in P[a,e][y] for a in ids for y in (10,15)))
        self.assertEqual({a for a in ids if a in P[a,e][20]},{10,15})
        # Every possible first unit is obtained by an isometry of the entire table.
        marks={i for i in ids if i in rows[i]}
        self.assertEqual(len(marks),6)
        for i in marks:
            a,b=points[i]
            g=[points.index(((a*r-2*b*t)%5,(b*r+a*t)%5)) for r,t in points]
            self.assertEqual(g[e],i)
            self.assertEqual(set(g),set(ids))
            self.assertTrue(all(B(g[j],g[k])==B(j,k) for j,k in product(ids,repeat=2)))
        # At e, no self-contacting second mark gives even one turn of (0,1).
        for f in marks:
            steps,turns,checks,bad=motions(rows,e,f,axes,P)
            self.assertFalse(turns[points.index((0,1))])
            self.assertEqual(sum(map(bool,turns)),1)
            self.assertFalse(all(steps) and not bad)
        # Off scale there are four perpendicular marks giving both motions.
        for s in range(1,5):
            f=points.index((0,s))
            self.assertNotIn(f,marks)
            steps,turns,checks,bad=motions(rows,e,f,axes,P)
            self.assertEqual(steps,[{points.index(((r+1)%5,t))} for r,t in points])
            turn=[points.index(((t*pow(s,-1,5))%5,(-r*pow(2*s,-1,5))%5)) for r,t in points]
            self.assertEqual(turns,[{u} for u in turn])
            self.assertEqual(bad,[])
            self.assertEqual(turn[f],e)
            self.assertNotEqual(B(turn[e],turn[e]),1)
            self.assertTrue(all((2*s*s*B(turn[i],turn[j]))%5==B(i,j)
                                for i,j in product(ids,repeat=2)))

    def test_exchange_with_steps(self):
        # This example has genuine roots away from the unit but lacks common reading.
        rows=[r&set(range(10)) for r in clique_extension()[:10]]
        _,lost,unit,axes,P=evaluate(rows,1)
        self.assertEqual((lost,unit),(set(),{2:{3},3:{2}}))
        routes=list(exchange(rows,1,axes[1],P))
        self.assertTrue(routes)
        self.assertTrue(all(1 in rows[r[-1]] for r in routes))
        self.assertFalse(inspect_table(rows,1)[0][7])


if __name__=='__main__':
    unittest.main()
