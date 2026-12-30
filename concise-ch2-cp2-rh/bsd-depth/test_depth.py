"""Exact coordinate checks, independent of the kernel, and audit controls."""
from fractions import Fraction as Q
from itertools import product
import gzip
import json
import unittest

import check_depth as audit
from check_depth import NS, BRANCH, points
from test_split import multiply as mul

UNIT = (Q(1), Q(0))
ZERO = (Q(0), Q(0))
FOUR = (Q(4), Q(0))
PAIRS = tuple((Q(1, 2), Q(sign, 2)) for sign in (-1, 1))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def keep(x):
    return mul(x, (x[0], -x[1])) == UNIT


def trace(x):
    d = sub(add(x, x), UNIT)
    return add((3, 0), mul(d, d))


def area(n, z, u):
    # Shift both columns [[n+z,z],[1,1]].
    return (n+z-u)*(1-u)-z


class Coordinates(unittest.TestCase):
    def test_pair_and_double(self):
        for x in product((Q(k, 2) for k in range(-6, 7)), repeat=2):
            y = sub(UNIT, x)
            self.assertEqual(trace(x), mul(FOUR, sub(UNIT, mul(x, y))))
            self.assertEqual(keep(x) and keep(y), x in PAIRS)
            self.assertEqual(trace(x) == ZERO, x in PAIRS)
            d = add(x, x)
            blank = mul(d, mul(d, d)) == (-8, 0)
            self.assertEqual(blank and d[1] != 0, x in PAIRS)
        self.assertTrue(keep(UNIT))
        self.assertFalse(keep(ZERO))
        self.assertNotEqual(trace(UNIT), ZERO)
        self.assertEqual(trace((Q(1, 2), 0)), (3, 0))

    def test_coefficients_from_readings(self):
        coefficients = []
        for x in PAIRS:
            t = trace(add(x, UNIT))
            r = mul((Q(1, 2), 0), trace(add(x, (2, 0))))
            j = sub(r, t)
            m = sub(t, j)
            self.assertEqual(j, FOUR)
            self.assertEqual(m, mul(j, sub(x, sub(UNIT, x))))
            self.assertNotEqual(m, ZERO)
            coefficients.append(m)
            for d in product((Q(k, 3) for k in range(-5, 6)), repeat=2):
                self.assertEqual(trace(add(x, d)), mul(d, add(m, mul(j, d))))
            # Shifting the coefficients in opposite directions fools the first sample.
            self.assertEqual(add(add(m, UNIT), sub(j, UNIT)), t)
            self.assertNotEqual(add(add(m, UNIT), mul((2, 0), sub(j, UNIT))), r)
        self.assertEqual(add(*coefficients), ZERO)

    def test_areas_at_two_shifts(self):
        for n in (2, 5, 13, 17, 37):
            self.assertEqual(area(n, -3, 1), 3)
            self.assertEqual(area(n, -3, 2), 8-n)
            for z, u in product(map(Q, (-3, 0, 1, 2, 5, Q(-1, 3))), repeat=2):
                c = n+1+z
                self.assertEqual(area(n, z, u) - area(n, z, 1), (u-1)*(u+1-c))

    def test_point_counts_are_different(self):
        # Good split primes. The extra point at infinity is counted once.
        for p, expected in ((5, 6), (13, 16), (17, 18), (37, 28)):
            size = 1 + sum((y*y-x**3-8) % p == 0 for x, y in product(range(p), repeat=2))
            self.assertEqual(size, expected)
            self.assertNotEqual(area(p, -3, 1), size)
            self.assertEqual(area(p, -size, 1), size)
            for u in (Q(0), Q(1), Q(2), Q(-2, 3)):
                self.assertEqual(area(p, -size, u), p - (p+1-size)*u + u*u)
            self.assertGreaterEqual(area(p, -size, 2), 0)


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
        for symbol, other in (("BDKeep", "BSDOrderOne"), ("BDKeep", "BDRead"),
                              ("BDRead", "SixthPair"), ("BDExpansion", "BMRank"),
                              ("bd_unique", "bd_expand"), ("bd_bound", "bd_norm")):
            with self.subTest(symbol=symbol, other=other):
                deps = self.data[NS+symbol][3]
                deps.append(NS+other)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_comparisons(self):
        for label, parts in (("BDLaw", ("BDKeep", "BMRank", "Casimir", "FibrePoint", "BSDOrderOne", "BDExpansion", "BSDRankOne")),
                             ("BDRoots", ("Critical", "BDExpansion")),
                             ("BDRange", ("Smaller", "CountPrime", "BIShift")),
                             ("BDResult", ("BDLaw", "BDRoots", "BDRange"))):
            deps = self.data[NS+label][3]
            for short in parts:
                with self.subTest(label=label, missing=short):
                    index = deps.index(NS+short)
                    deps.pop(index)
                    try:
                        self.rejected("Missing statement component")
                    finally:
                        deps.insert(index, NS+short)

    def test_supplier_change(self):
        self.data[NS+"bm_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
