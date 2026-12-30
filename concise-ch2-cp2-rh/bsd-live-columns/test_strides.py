"""Independent arithmetic checks on the original rows. No input to Lean."""
from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest

old = run_path(str(Path(__file__).resolve().parents[1] / "bsd-signed-support/test_signed_totals.py"))
general = old["general"]
layers, anchored = old["layers"], old["anchored"]


def stride(row, scale):
    n = len(row) - 1
    return sum((n+1-scale*d)*row[d] for d in range(1, n//scale+1))


def reading(row, p, depth, places, marks):
    """BMvRead after depth passes, with the current signed stride row."""
    a = p - (len(places - marks) + depth)
    return stride(row, 1) + p*stride(row, p*p) - a*stride(row, p)


class Strides(unittest.TestCase):
    def cancellation(self, curve, mark, p, row, t, loss, next_value):
        n = len(row) - 1
        self.assertEqual(general["error"](*curve, *mark), 0)
        cells = {(x,y) for x in range(p) for y in range(p)
                 if general["error"](*curve,x,y) % p == 0}
        self.assertEqual(len(cells)+1, general["count"](*curve,p))
        picked = {(mark[0] % p,mark[1] % p)}
        self.assertLessEqual(picked, cells)
        u = anchored(row,t)
        self.assertEqual(stride(u,1)-stride(anchored(row,t//p),1), loss)
        self.assertNotEqual(loss, 0)
        self.assertEqual([stride(u,p**i) for i in (1,2,3)], [0,next_value,0])
        self.assertEqual(reading(u,p,1,cells,set()), reading(u,p,1,cells,picked))
        shifted = tuple(u[d//p] if d % p == 0 else 0 for d in range(n+1))
        self.assertEqual(reading(shifted,p,1,cells,set()) - reading(shifted,p,1,cells,picked),
                         next_value)

    def test_zero_first_stride(self):
        curve, n = (7,-6), 49
        row = layers(curve)[1][:n+1]
        self.assertEqual(stride(row,1), -165)
        self.assertGreater(15*165,n*n)
        self.assertEqual([stride(anchored(row,t),1) for t in range(1,6)],
                         [-74,-60,-50,-60,-174])
        self.cancellation(curve,(2,4),5,row,5,-100,25)

    def test_prime_moment(self):
        curve = (7,-6)
        row, seen = old["SignedTotals"]().compare(curve,1,None,79,28,55,(-225,85482,63,62))
        self.assertEqual(min(y for y,_ in list(seen.values())[:-1]), -202)
        self.assertEqual(seen[55], (-332,85589))
        self.cancellation(curve,(2,4),5,row,55,-220,55)

    def test_composite_moment(self):
        curve = (3,5)
        row, seen = old["SignedTotals"]().compare(curve,1,None,95,26,7,(-355,147603,192,161))
        self.assertEqual([y for y,_ in seen.values()], [20,-254,-139,-254,20,-239,-356])
        self.cancellation(curve,(-1,1),7,row,7,-376,47)

    def test_bound_with_and_without_mask(self):
        live = set()
        curve = (7,-6)
        for i,row in enumerate(layers(curve)):
            for n in (12,23,49,79,95,100):
                for p in (2,3,5,7,11):
                    if gcd(p,n) != 1:
                        continue
                    for v in (1,13,17*19):
                        u = anchored(row[:n+1],v*p)
                        short = anchored(row[:n+1],v)
                        z = sum(accumulate(u))-sum(accumulate(short))
                        m = max(abs(stride(u,p**j)) for j in range(1,i+3))
                        self.assertLessEqual(abs(z),2**i*(1+2*p)*m)
                        if z:
                            live.add((i,general["omitted"](*curve)%p == 0))
                            self.assertGreater(m,0)
        self.assertEqual(live,{(i,masked) for i in range(5) for masked in (True,False)
                               if i or not masked})

    def test_intersection_decrements_count(self):
        # The same cell twice contributes once. The two opposite points here remain distinct.
        curve = (7,-6)
        row = layers(curve)[2][:80]
        p = 5
        cells = {(x,y) for x in range(p) for y in range(p)
                 if general["error"](*curve,x,y) % p == 0}
        first, second = {(2,4)}, {(2,1)}
        self.assertLessEqual(first | second,cells)
        scale = stride(row,p)
        self.assertNotEqual(scale,0)
        before = reading(row,p,2,cells,set())
        for other in [first,second]:
            after = reading(row,p,2,cells,first | other)
            self.assertEqual(before-after,(2-len(first & other))*scale)


if __name__ == "__main__":
    unittest.main()
