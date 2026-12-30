"""Finite checks of removing rational hits on one cubic and rereading its coefficients."""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path
import unittest


general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general" / "readings.py"))
D = 217
CURVE = (0, D**3)
MASK = general["omitted"](*CURVE)
P, Q = (-42, 3185), (1302, 47089)


def tangent(x, y):
    slope = F(3*x*x, 2*y)
    z = slope*slope - 2*x
    return z, y + slope*(z-x)


def cell(point, p):
    x, y = (v.numerator * pow(v.denominator, -1, p) % p for v in point)
    return 1 + x + p*y


def grid(p):
    return {1+x+p*y for y in range(p) for x in range(p)
            if general["error"](*CURVE, x, y)**2 % p == 0}


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = tuple(general["layers"](*CURVE))

    def test_removal_and_dependence(self):
        # The two distances in bsd-directions/ORDER.md are independent
        # modulo squares and the anchor class 3. The tangent is already forced by P.
        third = tangent(*P)
        self.assertEqual(third[0], F(357816, 4225))
        self.assertEqual(third[0]+D, F(1129, 65)**2)
        for point in (P, Q, third):
            self.assertEqual(general["error"](*CURVE, *point), 0)
        r, s = P[0]+D, Q[0]+D
        self.assertEqual((r, s), (7*5**2, 31*7**2))
        for v in (r, s, r*s):
            self.assertTrue(all(isqrt(k)**2 != k for k in (v, 3*v)))
        exceptional = set()
        for p in general["PRIMES"]:
            if p > 139 or MASK % p == 0:
                continue
            hits = grid(p)
            self.assertEqual(1+len(hits), general["count"](*CURVE, p))
            for pair in ((P, Q), (P, third)):
                x, y = pair[1]
                if x.denominator*y.denominator*(x-P[0]).numerator % p == 0:
                    exceptional.add(p)
                    continue
                i, j = (cell(pt, p) for pt in pair)
                self.assertNotEqual(i, j)
                self.assertTrue({i, j} <= hits)
                self.assertEqual((hits-{i})-{j}, (hits-{j})-{i})
                for depth, remaining in enumerate((hits, hits-{i}, hits-{i, j})):
                    self.assertEqual(1+len(remaining)+self.rows[depth][p], p+1)
        self.assertEqual(exceptional, {5, 13, 131})

    def test_cells_see_both_coordinates(self):
        opposite = (P[0], -P[1])
        third = tangent(*P)
        # At 19 the three different pairs of marks all have the same count.
        p = 19
        hits = grid(p)
        marks = [{cell(a, p), cell(b, p)} for a, b in
                 ((P, Q), (opposite, Q), (P, third))]
        self.assertEqual(len(set(map(frozenset, marks))), 3)
        for pair in marks:
            self.assertEqual(len(pair), 2)
            self.assertTrue(pair <= hits)
            self.assertEqual(1+len(hits-pair)+self.rows[2][p], p+1)
        self.assertEqual(cell(P, p) % p, cell(opposite, p) % p)
        self.assertNotEqual(cell(P, p), cell(opposite, p))
        # An individual prime may miss this distinction.
        self.assertEqual(cell(P, 5), cell(opposite, 5))

    def test_exceptions_are_local(self):
        third = tangent(*P)
        for p in (5, 13):
            with self.assertRaises(ValueError):
                cell(third, p)
        p = 131
        i, j = cell(P, p), cell(third, p)
        self.assertEqual(i, j)
        hits = grid(p)
        self.assertEqual(len(hits-{i, j}), len(hits)-1)
        self.assertEqual(p-len(hits-{i, j}), self.rows[1][p])
        for p in (5, 13, 131):
            self.assertNotEqual(MASK % p, 0)
            self.assertEqual(self.rows[2][p], self.rows[0][p]+2)

    def test_all_prime_powers(self):
        for p in general["PRIMES"]:
            power = p
            while power < len(self.rows[0]):
                if MASK % p == 0:
                    self.assertEqual((self.rows[0][power], self.rows[1][power]), (0, 1))
                for old, new in zip(self.rows, self.rows[1:]):
                    self.assertEqual(new[power], old[power]+new[power//p])
                power *= p
        # Substituting the changed trace into the original quadratic misses the divisor pass.
        self.assertEqual(self.rows[2][19**2], 32)
        self.assertEqual(self.rows[2][19]**2 - 19, 17)
