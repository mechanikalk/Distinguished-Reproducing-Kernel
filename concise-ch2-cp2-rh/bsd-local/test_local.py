"""Exact coordinate comparisons and attempts to tamper with the kernel record."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import gzip
import json
import unittest

import check_local as audit
from check_local import BRANCH, NS, points
from test_height import bits, expand, partner


PRIMES = tuple(p for p in range(2, 128) if all(p % d for d in range(2, isqrt(p) + 1)))


def scan(p):
    for step in range(1, p*p+1):
        y, x = divmod(step-1, p)
        if (x*x*x+8) % p == y*y % p:
            yield x, y


def columns(p, z, d):
    """Read trace and shifted area of the two columns, without a point count."""
    (u, h), (v, g) = (p+z, z), (1, 1)
    return u+g, (u-d)*(g-d)-h*v


class Coordinates(unittest.TestCase):
    def test_grid(self):
        for p in PRIMES:
            actual = list(scan(p))
            expected = {(x, y) for x, y in product(range(p), repeat=2) if (y*y-x**3-8) % p == 0}
            self.assertEqual(expected, set(actual))
            self.assertEqual(len(actual), len(expected))

    def test_critical(self):
        found = {(p, x, y) for p in PRIMES for x, y in scan(p)
                 if 3*x*x % p == 0 and 2*y % p == 0}
        self.assertEqual(found, {(2,0,0), (3,1,0)})
        self.assertEqual(list(scan(2)), [(0,0), (1,1)])

    def test_unchanged_reference(self):
        for p in PRIMES:
            affine = set(scan(p))
            if p != 2:
                three = {(x % p, y % p) for x, y in ((1,3), (2,4), (2,-4))}
                self.assertEqual(len(three), 3)
                self.assertTrue(three <= affine)
            self.assertEqual(columns(p, -3, 1)[1] == len(affine)+1, p == 2)

    def test_readings(self):
        # Compare both split and inert rational primes in the Gaussian grid.
        for p, expected in [(5,0), (7,-4), (13,-2), (17,0), (19,-8), (31,-4), (37,10)]:
            affine = len(list(scan(p)))
            self.assertEqual(p-affine, expected)
            trace, area = columns(p, -(1+affine), 1)
            self.assertEqual((trace, area), (expected, 1+affine))

    def test_iff(self):
        for p in PRIMES:
            a = len(list(scan(p)))
            for r in range(-3*p-5, 4):
                t, area = columns(p, r, 1)
                self.assertEqual(t+a == p, area == 1+a)
                self.assertEqual(t+a == p, r == -(1+a))
            t, area = columns(p, -(1+a), 1)
            self.assertEqual(t == 0, a == p)
            self.assertGreater(area, 0)

    def test_analytic_estimate(self):
        for p in PRIMES:
            if p <= 3:
                continue
            pts = list(scan(p))
            self.assertEqual([y for x, y in pts if x == p-2], [0])
            trace = p - len(pts)
            self.assertLessEqual(abs(trace), p-1)
            # Second column of the same update starts at the two units.
            z = -(1+len(pts))
            x, h = 1, 1
            h = h + z*x
            x = p*x+h
            self.assertEqual(x, trace)
            a, b = 1, trace
            for k in range(2, 10):
                a, b = b, trace*b - p*a
                h = h + z*x
                x = p*x+h
                self.assertEqual(x, b)
                self.assertLessEqual(abs(b), p**k)
        u = Q(4,5)
        self.assertEqual(u**4+2*u**6, Q(14592,15625))
        self.assertLess((u**4+u**6)/(1-u**6), 1)

    def test_shift(self):
        for p in PRIMES:
            count = 1 + len(list(scan(p)))
            for d in (-2, 0, 1, 2, p, Q(5, 3), Q(-7, 4)):
                t, area = columns(p, -count, d)
                self.assertEqual(area + d*t, p + d*d)
                self.assertEqual(columns(p, 1-count, d)[0]-t, 1)
                if p > 3:
                    u = Q(d, p)
                    self.assertEqual(Q(area, p), 1-(p+1-count)*u+p*u*u)

    def test_exchange(self):
        generated = {point for point in expand() if bits(point)[0]}
        self.assertTrue(generated)
        for point in generated:
            x = point[0]
            y, v = partner(point)
            self.assertFalse(bits((y,v))[0])
            for s, d, g in product((-8, -3, 0, Q(-1, 2)), (-1, 1, 2), (1, 2, Q(1, 3))):
                def change(a, shift):
                    return (columns(2, s, shift)[1] - columns(2, (a-1)**2, shift)[1])/shift
                fits = change(x,d)/(x+2) == change(y,g)/(y+2)
                trace, area = columns(2, s, 1)
                self.assertEqual(fits, trace == 0)
                self.assertEqual(fits, area == 1 + len(list(scan(2))))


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
        for name, bad in (("BQCount", "BIShift"), ("BQArea", "BQCount"),
                          ("BQPoint", "HVAt"), ("BQExchange", "BSDOrderOne"),
                          ("BQCritical", "BQCount"), ("BQGrid", "BQPoint"),
                          ("BQRepeat", "Box"), ("BQTerms", "BQCount")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BQResult", "BQPrime"), ("BQResult", "BHOne"),
                           ("BQResult", "BQExchange"), ("BQPrime", "BQGrid"),
                           ("BQPrime", "BQCritical"), ("BQPrime", "CountRead"),
                           ("BQArea", "BIShift"), ("BQCount", "CountRead"),
                           ("BQPrime", "BQTerms"), ("BQTerms", "BQRepeat")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bh_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
