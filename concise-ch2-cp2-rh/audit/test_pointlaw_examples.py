"""Point quantifiers on small tables and exact projection examples."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import unittest

from test_contactlaw_examples import evaluate
from test_reread_examples import directions


def point_test(rows):
    """Evaluate the first-order condition without enumerating actions."""
    pts=range(len(rows))
    cells=list(product(pts,repeat=2))
    axes=directions(rows)

    def agree(k,x,y):
        return rows[x]&axes[k]==rows[y]&axes[k]

    # Keep joint projections directed. ThreeProjections has two
    # backward steps and one forward step starting at (d,o).
    edges={s:set() for s in cells}
    for e in pts:
        if e not in rows[e]:
            continue
        for f,k in cells:
            if not rows[f] or rows[f]&axes[e] or e not in rows[k]:
                continue
            im=[{a for a in axes[e] if agree(k,x,a)} for x in pts]
            for x,y in cells:
                if agree(f,x,y):
                    edges[x,y].update(product(im[x],im[y]))
    stable=[]
    for d,o in cells:
        if rows[o]:
            continue
        mid={target for out in edges.values() if (d,o) in out for target in out}
        short={s for s in cells if edges[s]&mid}
        if all((s in short)==(t in short) for s in cells for t in edges[s]):
            stable.append(short)

    def share(e,p,x,i):
        return i in axes[x] and any(axes[t]&rows[p]&rows[i] for t in rows[e]&rows[x])

    @lru_cache(None)
    def path(e,p,x,i):
        if any((x in a)!=(i in a) for a in axes):
            return False
        if not rows[x] and not rows[i]:
            return True
        return any(share(e,p,b,c) and share(b,c,x,i) for b,c in cells)

    tests={}
    for e in pts:
        full=[]
        for p in pts:
            P=[{i for i in pts if path(e,p,x,i)} for x in pts]
            if all(P) and set().union(*P)==set(pts):
                full.append(P)
        tests[e]=[(P,R) for P,R in product(full,repeat=2)
                  if all((y in rows[x])==(j in rows[i])
                         for x,y in cells for i in P[x] for j in R[y])]

    @lru_cache(None)
    def match(e,x,y,u,v):
        return all((y in rows[i])==(v in rows[j])
                   for P,_ in tests[e] for i in P[x] for j in P[u])

    @lru_cache(None)
    def reads(z,x):
        for a,e in cells:
            if any(z in A and a not in A for A in axes):
                continue
            if not any(not rows[a] or any(x in rows[i] for i in P[z]) for P,_ in tests[e]):
                continue
            if not all(match(e,i,j,y,a) for P,R in tests[e] for y in axes[z]
                       for i in P[y] for j in R[x]):
                continue
            if any(all(not match(e,u,z,z,v) or match(e,v,u,z,a) for v in pts) for u in pts):
                return True
        return False

    for r,k,t,x in product(pts,repeat=4):
        out=any((r,k) in block and (r,z) in block and z in rows[t] and reads(z,x)
                for block in stable for z in pts)
        if (t in rows[k])!=out:
            return False
    return True


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def scale(c,a):
    return tuple(c*x for x in a)


class PointExamples(unittest.TestCase):
    def test_every_small_table(self):
        count=0
        for n in range(4):
            for code in range(1<<(n*n)):
                rows=[{j for j in range(n) if code & (1<<(n*i+j))} for i in range(n)]
                old=all(rows[k]==v for (r,k,x),v in evaluate(rows).items())
                self.assertEqual(point_test(rows),old,(n,code))
                self.assertEqual(old,code==0)
                count+=1
        self.assertEqual(count,531)

    def test_exact_three_projections(self):
        # Rational dot products illustrate the projection calculation.
        # This test makes no claim that the field obeys the whole equation.
        zero=(0,0)
        for e in [(1,0),(0,1),(F(3,5),F(4,5)),(F(-5,13),F(12,13))]:
            f=(-e[1],e[0])
            self.assertEqual(dot(e,e),1)
            self.assertEqual(dot(e,f),0)
            for c,i,j in product(range(-2,3),repeat=3):
                d=scale(c,e)
                y=(i,j)
                x=add(d,y)
                b=scale(dot(y,e),f)

                def project(pair,k):
                    a,z=pair
                    self.assertEqual(dot(k,e),1)
                    self.assertEqual(dot(f,a),dot(f,z))
                    return scale(dot(k,a),e),scale(dot(k,z),e)
                src=add(d,b),b
                self.assertEqual(project(src,e),(d,zero))
                self.assertEqual(project(src,add(e,f)),project((x,y),e))
                self.assertEqual(add(x,scale(-1,y)),d)

    def test_collapsed_pair(self):
        e,f,z=(1,0,0,0),(0,1,0,0),(1,0,1,0)
        for k in (e,f):
            self.assertEqual(dot(k,e),dot(k,z))
        self.assertEqual(dot(e,z),1)
        self.assertEqual(dot(z,z),2)
        self.assertNotEqual(dot(z,e)==1,dot(z,z)==1)


if __name__=='__main__':
    unittest.main()
