"""Coordinate checks and negative controls. No coordinate computation enters Lean."""
from itertools import product
from fractions import Fraction
from math import prod
import gzip
import json
import unittest

import check_identity as audit
from check_identity import BRANCH, NS, points


def columns(word, z):
    """Propagate the constant, linear and quadratic coefficients in a shift."""
    def run(u, h):
        u, h = [u, 0, 0], [h, 0, 0]
        for n in word:
            h = [h[j] + z*u[j] + (u[j-1] if j else 0) for j in range(3)]
            u = [n*u[j] + h[j] for j in range(3)]
        return list(zip(u, h))
    return [a + b for a, b in zip(run(1, 0), run(0, 1))]


def area(column):
    u, h, v, g = column
    return u*g - v*h


def shift(column, s):
    u, h, v, g = column
    return u-s, h, v, g-s


class Readings(unittest.TestCase):
    def test_twice(self):
        roots = set()
        for length in range(6):
            for word in product((2, 5, 13), repeat=length):
                n = prod(word)
                for z in (-14, -6, -3, -1, 0, 2, Fraction(1, 3)):
                    old, change, _ = columns(word, z)
                    c, t = old[0] + old[3], change[0] + change[3]
                    self.assertEqual(area(old), n)
                    self.assertEqual(area(shift(old, n)), n*(1+n-c))
                    # Compute twice by walking the original word twice.
                    raw, first, second = columns(word + word, z)
                    residual = shift(raw, -n)
                    self.assertEqual(residual, tuple(c*x for x in old))
                    self.assertEqual(area(residual), n*c*c)
                    if c:
                        self.assertNotEqual(area(residual), 0)
                        continue
                    roots.add((word, z))
                    self.assertEqual(residual, (0, 0, 0, 0))
                    self.assertEqual(first, tuple(t*x for x in old))
                    # Compute the degree-two coefficient of the determinant.
                    terms = (residual, first, second)
                    lead = sum(a[0]*b[3] - a[1]*b[2] for a, b in zip(terms, reversed(terms)))
                    self.assertEqual(lead, area(first))
                    self.assertEqual(lead, n*t*t)
                    self.assertNotEqual(lead, 0)
                    for d in (-3, 1, Fraction(2, 5)):
                        shifted = columns(word, z+d)[0]
                        gap = Fraction(shifted[0]+shifted[3]-c, d)
                        moved = shift(columns(word + word, z+d)[0], -n)
                        self.assertEqual(area(moved), d*d*n*gap*gap)
        self.assertTrue({((2,), -3), ((2, 2, 2), -3), ((5,), -6), ((13,), -14)} <= roots)

    def test_split_and_center(self):
        at_split, chg, _ = columns((2,), -3)
        self.assertEqual(at_split, (-1, -3, 1, 1))
        self.assertEqual(chg[0]+chg[3], 1)
        self.assertEqual(area(shift(at_split, 2)), 6)
        self.assertEqual(area(columns((2, 2), -3)[1]), 2)
        for n in (2, 5, 13):
            for z in range(-20, 11):
                u, h, v, g = mat = columns((n,), z)[0]
                self.assertEqual(area(shift(mat, n)), -n*z)
                self.assertFalse(u+g == 0 and area(shift(mat, n)) == 0)
                for s in (-3, 0, 1, Fraction(2, 7), n):
                    self.assertEqual(area(shift(mat, s)), n+s*s-s*(u+g))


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

    def test_extra_hypothesis(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_rank_assumes_order(self):
        self.data[NS + "BIRankTwo"][3].append(NS + "BIOrderTwo")
        self.rejected("Dependent measurements")

    def test_order_assumes_rank(self):
        self.data[NS + "BIOrderTwo"][3].append(NS + "BISigned")
        self.rejected("Dependent measurements")

    def test_local_assumes_trace(self):
        self.data[NS + "BIShift"][3].append(NS + "HVAt")
        self.rejected("Dependent measurements")

    def test_missing_local_comparison(self):
        self.data[audit.RESULT][3].remove(NS + "BILocal")
        self.rejected("Missing statement component")

    def test_changed_supplier(self):
        self.data[NS + "bsd_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
