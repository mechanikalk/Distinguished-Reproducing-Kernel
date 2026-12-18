"""Exact tests for both versions of return with the same probe."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
import unittest

from test_pointlaw_examples import point_test
from test_recenter_examples import all_edges, components
from test_reread_examples import directions


def direct(rows):
    """Evaluate PairLink by walking, and paired changes by full relations."""
    pts=range(len(rows))
    cells=list(product(pts,repeat=2))
    axes=directions(rows)
    blocks=components(all_edges(rows))

    def images(x,side):
        choices=[a for a in pts if all((a in A)==(x in A) for A in axes)]
        return [s for m in range(1,1<<len(choices))
                if (s:=tuple(a for j,a in enumerate(choices) if m>>j&1)) and
                all(side[a]==side[s[0]] for a in s)]

    # Paired changes are onto. A multivalued image on the left
    # has identical rows, and one on the right has identical columns.
    def moves(side):
        return [H for H in product(*(images(x,side) for x in pts))
                if set().union(*H)==set(pts)]

    columns=[{x for x in pts if y in rows[x]} for y in pts]
    pairs=[(H,G) for H,G in product(moves(rows),moves(columns))
           if all((y in rows[x])==(j in rows[i])
                  for x,y in cells for i in H[x] for j in G[y])]
    assert pairs

    @lru_cache(None)
    def match(x,y,u,v):
        return all((y in rows[i])==(v in rows[j]) for H,_ in pairs
                   for i in H[x] for j in H[u])

    @lru_cache(None)
    def test(z,x):
        if z not in rows[z]:
            return True
        if x in axes[z] and rows[x] and not any(x in rows[i] for H,_ in pairs for i in H[z]):
            return False
        return any(match(u,z,z,v) and
                   all(match(i,j,v,u) for H,G in pairs for i in H[z] for j in G[x])
                   for u in axes[z] for v in pts)

    def row(x,k):
        block=blocks[x,k]
        if not any(not rows[o] for d,o in block):
            return set()
        return {t for r,z in block if r==x and test(z,x) for t in columns[z]}

    return all(row(x,k)==rows[k] for x,k in cells)


def finite(rows):
    """Evaluate the point formula by directed projections and contact paths."""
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

    @lru_cache(None)
    def pair(z,p,q):
        if not all(any(path(z,b,x,i) for i in pts) and any(path(z,b,i,x) for i in pts)
                   for b in (p,q) for x in pts):
            return False
        return all((y in rows[x])==(j in rows[i]) for x,y in cells for i,j in cells
                   if path(z,p,x,i) and path(z,q,y,j))

    @lru_cache(None)
    def match(z,x,y,u,v):
        return all((y in rows[i])==(v in rows[j]) for b in pts if path(z,b,z,b)
                   for i,j in cells if path(z,b,x,i) and path(z,b,u,j))

    @lru_cache(None)
    def test(z,x):
        if z not in rows[z]:
            return True
        if x in axes[z] and rows[x] and not any(
                x in rows[p] and path(z,p,z,p) and pair(z,p,q) for p,q in cells):
            return False
        return any(match(z,u,z,z,v) and
                   all(match(z,b,j,v,u) for b in axes[z] for c in rows[b] if path(z,c,z,c)
                       for j in pts if path(z,c,x,j)) for u in axes[z] for v in pts)

    return all((t in rows[k])==any((x,k) in block and (x,z) in block and z in rows[t]
                                    and test(z,x) for block in stable for z in pts)
               for x,k,t in product(pts,repeat=3))


class ProbeExamples(unittest.TestCase):
    def test_small(self):
        checked=0
        for n in range(4):
            for m in range(1<<(n*n)):
                rows=[{j for j in range(n) if m>>(i*n+j)&1} for i in range(n)]
                expected=point_test(rows)
                self.assertEqual(finite(rows),expected,(n,m))
                self.assertEqual(direct(rows),expected,(n,m))
                self.assertEqual(expected,m==0,(n,m))
                checked+=1
        self.assertEqual(checked,531)

    def test_unaligned_opposite(self):
        # The substitution is on the tested comparisons. The full row can differ.
        # In this real coordinate example a paired change is (s,1/s).
        def dot(a,b):
            return sum(x*y for x,y in zip(a,b))
        k=(1,0)
        u=(3,0)
        v=(3,4)
        b=(3,0)
        x=(9,7)
        self.assertEqual(dot(u,k),dot(k,v))
        self.assertEqual(dot(v,u),dot(b,u))
        self.assertNotEqual(dot(v,(0,1)),dot(b,(0,1)))
        for s in (Fraction(-7,3),Fraction(5,4),Fraction(1)):
            i=tuple(s*c for c in k)
            j=tuple(c/s for c in x)
            self.assertEqual(dot(i,j),dot(b,u))

    def test_four(self):
        e=(1,0,0,0)
        f=(0,1,0,0)
        z=(1,0,1,0)
        def dot(a,b):
            return sum(x*y for x,y in zip(a,b))
        for axis in (e,f):
            self.assertEqual(dot(axis,e),dot(axis,z))
        self.assertEqual((dot(e,z),dot(z,z)),(1,2))


if __name__=='__main__':
    unittest.main()
