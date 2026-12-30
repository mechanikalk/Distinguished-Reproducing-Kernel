"""Independent coordinate checks and tests against changed proof records."""
from fractions import Fraction as F
from itertools import product
from math import gcd
import gzip
import json
import unittest

import check_twists as audit
from check_twists import BRANCH, NS, points
from test_local import PRIMES
from test_product import blocks


def trace(x):
    return (x-1)**2 + 3


def change(s, x, a):
    # Difference of shifted areas per unit shift.
    def area(z):
        return (2+z-a)*(1-a)-z
    return (area(s)-area((x-1)**2))/a


def scan(p, c):
    return {(x, y) for x in range(p) for y in range(p) if (y*y-x**3-c) % p == 0}


class Readings(unittest.TestCase):
    def test_four_cells(self):
        for c in range(100):
            self.assertEqual(scan(2, c), {(0, c%2), (1, (1+c)%2)})

    def test_reductions(self):
        for d in range(1, 32):
            for p in PRIMES[:16]:
                hits = scan(p, d**3)
                self.assertEqual([y for x, y in hits if x == -d % p], [0])
                critical = any(3*x*x % p == 2*y % p == 0 for x, y in hits)
                self.assertEqual(critical, 6*d % p == 0)
                self.assertTrue(0 < len(hits) < 2*p)
                self.assertLessEqual(abs(p-len(hits)), p-1)

    def test_coefficients(self):
        limit = 120
        for d in (1, 2, 3, 5, 7, 11, 12, 25, 33):
            local = {p: p-len(scan(p, d**3)) for p in PRIMES if p <= limit}
            values = [set() for _ in range(limit+1)]
            values[1].add(1)
            for a in range(1, limit+1):
                self.assertEqual(len(values[a]), 1)
                for p, t in local.items():
                    if p*a > limit:
                        break
                    prev = next(iter(values[a]))
                    sub = 0 if a % p else p*next(iter(values[a//p]))
                    values[p*a].add(0 if 6*d % p == 0 else t*prev-sub)
                u = 1
                for p, k in blocks(a):
                    if 6*d % p == 0:
                        u = 0
                        break
                    z = local[p]-1-p
                    v = h = 1
                    for _ in range(k):
                        h += z*v
                        v = p*v+h
                    u *= v
                self.assertEqual(values[a], {u})
                self.assertLessEqual(abs(u), a)
                if gcd(a, 6*d) != 1:
                    self.assertEqual(u, 0)

    def check_chord(self, x, u, m):
        d, r = 2*u, x+2
        t = F(12, r)
        y = t-2
        self.assertNotEqual(x, y)
        # Actual distances and the signed difference on the companion curve.
        R, S = u*r, u*t
        V, B = m*m, m*(R-S)
        self.assertEqual(R+S, V+3*d)
        self.assertEqual(R*S, 3*d*d)
        self.assertEqual(B*B, V*(V*V+6*d*V-3*d*d))
        self.assertEqual((V+3*d+B/m)/2, R)
        self.assertEqual((V+3*d-B/m)/2, S)
        v = m*m/u
        for z, h in ((x, r), (y, t)):
            X, Y = u*z, m*u*h
            self.assertEqual(Y*Y, X**3+d**3)
            self.assertEqual(trace(z), v*h)
            self.assertEqual(X+d, u*h)
        for s, a, b in product(map(F, (-8, -3, -1, 0, 1)), map(F, (-3, 2)), map(F, (-1, 1))):
            left, right = change(s, x, a)/r, change(s, y, b)/t
            self.assertEqual(left == right, s == -3)
            if left == right:
                self.assertEqual(left, v)

    def test_all_count_examples(self):
        for x, m in product(map(F, range(48)), map(F, (-3, -1, 1, 2))):
            self.check_chord(x, (x**3+8)*m*m, m*trace(x))

    def test_distinct_seeds(self):
        self.check_chord(F(0), F(1, 2), F(1))
        self.check_chord(F(2), F(1), F(1))
        for y in [F(1), F(-1)]:
            slope = 3*F(0)**2/(2*y)
            self.assertEqual(slope*slope-2*0, 0)
        self.assertEqual((3*F(2)**2/(2*4))**2-4, F(-7, 4))

    def test_distance_classes(self):
        for m, z in product(range(8), repeat=2):
            if m%2 or z%2:
                v = (2*m**4-6*m*m*z*z+6*z**4) % 8
                self.assertEqual(v, 2 if m%2 else 6)
                self.assertNotIn(v, {i*i % 8 for i in range(8)})

    def test_companion_classes(self):
        squares = {i*i % 9 for i in range(9)}
        for d, b in ((1, -1), (2, -1), (2, 2)):
            for m, z in product(range(9), repeat=2):
                if m%3 or z%3:
                    v = b*m**4 + 6*d*m*m*z*z + (-3*d*d//b)*z**4
                    self.assertNotIn(v % 9, squares)
        self.assertEqual((-2)*((-2)**2+12*(-2)-12), 8**2)

    def test_order_zero_bound(self):
        v = F(1, 2)
        self.assertEqual((5-4*v)*v**4/(1-v)**2, F(3, 4))


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.kinds = points.declarations(points.files(pkg=BRANCH), BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_full(self):
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_dependent_measurements(self):
        for name, bad in (("BYChord", "BPTrace"), ("BYChord", "BMFit"),
                          ("BYChord", "BQCount"), ("BYCounts", "BYChord"),
                          ("by_partner", "BJPoint"), ("by_meet", "by_fit"),
                          ("by_finite", "BSDOrderOne"), ("by_two", "BQCritical")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BYResult", "BXResult"), ("BYResult", "BYFamily"),
                           ("BYResult", "BYExample"), ("BYResult", "BXSecond"),
                           ("BYExample", "BHClosed"), ("BYCounts", "BXCoefficients"),
                           ("BYFamily", "BYCounts"), ("BYFamily", "BPTrace"),
                           ("BYFamily", "BMFit"), ("BYPrime", "BQCount")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bx_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
