"""Check what fails when one input of live_criterion is omitted.

These finite evaluations are independent of the Lean kernel replay.
"""
from itertools import product
import unittest

import test_clique as six
import test_agreement_example as large
from test_exact import finite


def small(rows, e):
    axes, reads, _, _, _, cells, _, _ = finite(rows)
    pts = range(len(rows))
    live = [x for x in pts if rows[x]]
    common = all(any(reads[k][x] == reads[k][y] for k in live)
                 for x, y in product(pts, repeat=2))

    def cross(f, k):
        return {(a,b,z) for t in axes[f] for x in pts if reads[f][x] == reads[f][t]
                for a,b,z in product(axes[e],repeat=3)
                if reads[k][t] == reads[k][b] and reads[e][x] == reads[e][a] and
                reads[k][x] == reads[k][z]}

    triples = comparisons = 0
    law = True
    for f, d, k in product(pts, repeat=3):
        if reads[e][f] or e not in rows[d] or f not in rows[d] or e not in rows[k]:
            continue
        triples += 1
        cd, ck = cross(f,d), cross(f,k)
        for a,b,z in ck:
            for u in pts:
                if (e,a,u) in cd:
                    for v in pts:
                        comparisons += 1
                        if ((u,b,v) in ck) != ((e,z,v) in cd):
                            law = False
    return (e in rows[e], any(x not in rows[x] for x in live), cells, common, law), triples, comparisons


def triangle():
    return [{six.points.index(y) for y in six.row[x]} for x in six.points]


class IndependentTests(unittest.TestCase):
    def test_diagonal(self):
        h, triples, comparisons = small(triangle(),1)
        self.assertEqual(h, (True,False,True,True,True))
        self.assertEqual(triples,6)
        self.assertGreater(comparisons,0)

    def test_return(self):
        rows = triangle()
        rows[4].remove(4)
        h, triples, comparisons = small(rows,1)
        self.assertEqual(h, (True,True,False,True,True))
        self.assertGreater(triples,0)
        self.assertGreater(comparisons,0)

    def test_common_reading(self):
        # Blank plus (i,u) in F3 x F3. Contact iff u+v+ij=0.
        rows = [set()] + [{1+3*j+(-u-i*j)%3 for j in range(3)}
                          for i in range(3) for u in range(3)]
        h, triples, comparisons = small(rows,1)
        self.assertEqual(h, (True,True,True,False,True))
        self.assertEqual((triples,comparisons),(0,0))
        axes,reads,*_ = finite(rows)
        self.assertEqual(axes[1],{0,1,2,3})
        self.assertTrue(all(reads[k][0] != reads[k][1] for k in range(1,10)))

    def test_mark(self):
        # Use the 64-point example with its blank as the proposed mark.
        case = large.AgreementExample()
        case.test_geometry()
        case.test_exact_return()
        self.assertFalse(large.row[0])
        self.assertTrue(all(0 not in r for r in large.row))
        self.assertTrue(any(x not in large.row[x] for x in large.live))
        # Returns and common readings are independent of the mark.
        # Both orders hold vacuously when no d contacts the mark.
        self.assertFalse(any(0 in large.row[d] for d in large.pts))

    def test_order(self):
        # The 64-point path and composition tests check the other conditions
        # and exhibit explicit failures of the reverse implication.
        case = large.AgreementExample()
        case.test_geometry()
        case.test_exact_return()
        case.test_composition()


if __name__ == '__main__':
    unittest.main()
