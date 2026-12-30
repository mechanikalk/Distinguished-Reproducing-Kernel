"""Finite tests of the contact equation and the two Schur formulas."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
import unittest

from test_recenter_examples import all_edges, components
from test_reread_examples import directions
from test_germ_examples import compare as previous


def evaluate(rows):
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

    blocks=components(all_edges(rows))

    @lru_cache(None)
    def projects(z,x):
        for a in pts:
            if rows[a] and not any(a in H[z] for H in first):
                continue
            if any(sig[i,j]!=sig[y,a] for y in axes[z] for i,j in images2[y,x]):
                continue
            if any(all(sig[u,z]!=sig[z,v] or sig[v,u]==sig[z,a] for v in pts) for u in pts):
                return True
        return False

    result={}
    for (r,k),block in blocks.items():
        blank=any(not rows[o] for d,o in block)
        for x in pts:
            result[r,k,x]={t for p,z in block if p==r and blank and projects(z,x)
                           for t in cols[z]}
    return result


class ContactEquationExamples(unittest.TestCase):
    def test_all_small_tables(self):
        count=0
        for n in range(4):
            for code in range(1<<(n*n)):
                rows=[{j for j in range(n) if code & (1<<(n*i+j))} for i in range(n)]
                result=evaluate(rows)
                now=all(rows[k]==v for (r,k,x),v in result.items())
                self.assertEqual((now,now),previous(rows),(n,code))
                count+=1
        self.assertEqual(count,531)

    def test_identity_preserves_every_contact(self):
        rows=[{0,1},{0,1}]
        self.assertEqual(evaluate(rows),dict.fromkeys(product(range(2),repeat=3),set()))

    def test_schur_three(self):
        # Ordered rows, in contrast to Lean's columns.
        # Compare with the six-term alternating expansion using exact rationals.
        checked=zero=normalized=0
        for m in product((-1,0,1),repeat=9):
            a,b,c,d,e,f,g,h,i=m
            D=a*e-b*d
            if not a or not D:
                continue
            checked+=1
            det=a*e*i+b*f*g+c*d*h-c*e*g-b*d*i-a*f*h
            zero+=det==0
            s=e-Fraction(d*b,a)
            x=Fraction(c*e-b*f,D)
            y=Fraction(a*f-c*d,D)
            self.assertEqual((a*x+b*y,d*x+e*y),(c,f))
            t=i-g*x-h*y
            self.assertEqual(a*s*t,det)
            if e and i:
                normalized+=1
                self.assertEqual((s/e)*(t/i),Fraction(det,a*e*i))
        self.assertEqual((checked,zero,normalized),(8748,2468,4536))


if __name__=='__main__':
    unittest.main()
