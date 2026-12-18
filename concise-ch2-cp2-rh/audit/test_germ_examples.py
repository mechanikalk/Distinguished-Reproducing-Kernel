"""Finite relational checks and exact arithmetic checks independent of the proof ledger."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
import unittest

from test_recenter_examples import all_edges, components
from test_reread_examples import directions
from test_unitrow_examples import reverse


def compare(rows):
    """Enumerate all paired relations, including multivalued ones."""
    pts=range(len(rows))
    axes=directions(rows)
    pairs=list(product(pts,repeat=2))
    # Enumerate full, onto relations respecting every direction.
    def images(x):
        group=[y for y in pts if all((x in a)==(y in a) for a in axes)]
        return [frozenset(y for j,y in enumerate(group) if mask & (1<<j))
                for mask in range(1,1<<len(group))]
    motions=[H for H in product(*(images(x) for x in pts)) if set().union(*H)==set(pts)]

    # Pairing forces all images of the same input to have equal rows
    # (respectively columns), by surjectivity of the other relation.
    cols=[{x for x in pts if y in rows[x]} for y in pts]
    def single(values):
        return [H for H in motions if all(len({frozenset(values[i]) for i in S})==1 for S in H)]
    changes=[(H,G) for H in single(rows) for G in single(cols)
             if all((y in rows[x])==(next(iter(G[y])) in rows[next(iter(H[x]))]) for x,y in pairs)]
    assert changes
    # Retain only the distinct simultaneous image pairs.
    images2={(x,y):{(i,j) for H,G in changes for i in H[x] for j in G[y]} for x,y in pairs}
    first=set(H for H,_ in changes)
    sig={(x,y):frozenset(H for H in first if y in rows[next(iter(H[x]))]) for x,y in pairs}

    def read(k,x,y,a):
        return a in axes[k] and sig[x,y]==sig[k,a] and (not rows[a] or bool(sig[x,y]))

    blocks=components(all_edges(rows))

    @lru_cache(None)
    def endpoints(r,k):
        B=blocks[r,k]
        if not any(not rows[o] for d,o in B):
            return set()
        return {z for j,z in B if j==r}

    def shared(e,x,u,v):
        for i,j in images2[e,x]:
            for k,a in pairs:
                seen=rows[k] if a in axes[k] and sig[i,j]==sig[k,a] else set()
                for r in pts:
                    back={t for z in endpoints(r,k) if read(z,v,u,a) for t in cols[z]}
                    if seen!=back:
                        return False
        return True

    joint=all(any(sig[u,e]==sig[e,v] and shared(e,x,u,v)
                  for u,v in product(axes[e],repeat=2)) for e,x in pairs)
    old=not reverse(rows) and all(any(read(e,e,u,u) and read(e,u,e,v) and
        all((a in axes[e] and sig[i,j]==sig[e,a])==read(e,v,u,a)
            for i,j in images2[e,x] for a in pts) for u,v in pairs)
        for e,x in pairs if e in rows[e])
    return joint,old


class FiniteExamples(unittest.TestCase):
    def test_all_small_tables(self):
        for n in range(4):
            for code in range(1<<(n*n)):
                rows=[{j for j in range(n) if code & (1<<(n*i+j))} for i in range(n)]
                joint,old=compare(rows)
                self.assertEqual(joint,old,(n,code))

    def test_equal_table_without_a_blank(self):
        # Identity evaluation preserves Q, and the one row satisfies
        # the boxed point law. The first link still cannot end blank.
        rows=[{0}]
        self.assertEqual(directions(rows),[{0}])
        self.assertEqual(compare(rows),(False,False))

    def test_formal_coefficient(self):
        vals=[Fraction(0),Fraction(1,2),Fraction(-2,3),Fraction(3,4)]
        for s,sign,W,A in product(vals,[-1,1],vals,vals):
            q=sign*s**2
            t=1-q
            g=1-t**3
            E=(sign*g+g**2*W)/2
            R=(2*s)**2+s**4*A
            V=4*(sign*(2+t)-(t**2+t+1)**2*W)+3*A
            self.assertEqual(8*E+s**4*V,3*R)


if __name__=='__main__':
    unittest.main()
