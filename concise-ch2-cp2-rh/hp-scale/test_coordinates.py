"""Exact transfers between signed lines of repeated 1+i. No data enter Lean."""
from dataclasses import dataclass
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import gcd
from pathlib import Path
import unittest


spec = spec_from_file_location("common", Path(__file__).resolve().parents[1]
                              / "hp-common" / "test_coordinates.py")
common = module_from_spec(spec)
spec.loader.exec_module(common)


@dataclass(frozen=True)
class Term:
    """(x + i y) sqrt(d) with d square-free. Each slot has one radical."""
    x: F
    y: F = F(0)
    d: int = 1

    def star(self):
        return Term(self.x, -self.y, self.d)

    def __add__(self, other):
        if other == 0 or other == ZERO:
            return self
        if self == ZERO:
            return other
        if self.d != other.d:
            raise ValueError("Addition outside the single-radical coordinates")
        x, y = self.x + other.x, self.y + other.y
        return Term(x, y, self.d) if x or y else ZERO

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return Term(other) + (-1)*self

    def __mul__(self, other):
        if not isinstance(other, Term):
            other = Term(other)
        if self == ZERO or other == ZERO:
            return ZERO
        g = gcd(self.d, other.d)
        return Term(g*(self.x*other.x - self.y*other.y),
                    g*(self.x*other.y + self.y*other.x), (self.d//g)*(other.d//g))

    __rmul__ = __mul__


ZERO, ONE, I = Term(0), Term(1), Term(0, 1)
COUNTS = (1, 3, 5, 7)
X, Y = Term(2, 3), Term(1, -1)


def gain(a, b):
    return Term(1, 0, a) * Term(F(1, b), 0, b)


def table(u):
    return tuple(Term(x) + y*Term(1, 0, 3) for x, y in zip(*u, strict=True))


def pair(u, v):
    return common.walk.pair(u, tuple(z.star() for z in v))


class Line:
    def __init__(self, a, sign):
        site = common.Site(a, sign)
        self.n = table(site.n)
        self.unit_reading = table(site.observer(F(1)))
        self.mass = pair(table(site.part), self.n)

    def at(self, reading):
        return tuple(reading*z for z in self.unit_reading)

    def send(self, u, target, factor):
        return target.at(factor * pair(u, self.n))


class Transfer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = {(sign, a): Line(a, sign) for sign, a in product((-1, 1), COUNTS)}

    def test_signed_lines(self):
        for (sign, a), line in self.lines.items():
            with self.subTest(sign=sign, a=a):
                self.assertEqual(line.mass, Term(F(1, 2*a)))
                u = line.at(X)
                # The action uses a literal zero at the fixed endpoint.
                moved = common.walk.action(u)
                self.assertEqual((Term(moved[0]),) + moved[1:], line.at(Term(sign, 0, 3)*X))
                self.assertEqual(pair(u, self.lines[-sign, a].at(Y)), ZERO)
                for x, y in product((X, Y, ZERO), repeat=2):
                    b, c = line.at(x), line.at(y)
                    self.assertEqual(pair(b, line.n), x)
                    self.assertEqual(pair(c, line.n), y)
                    self.assertEqual(line.mass * pair(b, c), x*y.star())

    def test_scaled_and_unscaled_readings(self):
        for sign, a, b in product((-1, 1), COUNTS, COUNTS):
            with self.subTest(sign=sign, a=a, b=b):
                left, right = self.lines[sign, a], self.lines[sign, b]
                factor = gain(a, b)
                self.assertEqual(factor*factor, Term(F(a, b)))
                for x, y in product((X, Y), repeat=2):
                    u, v = left.at(x), left.at(y)
                    before = pair(u, v)
                    p, q = (left.send(z, right, factor) for z in (u, v))
                    self.assertEqual(pair(p, right.n), factor*x)
                    self.assertEqual(pair(p, q), before)
                    unchanged = pair(right.at(x), right.at(y))
                    self.assertEqual(unchanged, F(b, a)*before)
                    self.assertEqual(unchanged == before, a == b)

    def test_composition_and_phase(self):
        # A consistent choice of phase on each order gives a second
        # family of transfers. Each family composes on actual tables.
        phases = {1: ONE, 3: I, 5: -1*ONE, 7: -1*I}

        def phased(a, b):
            return phases[b] * phases[a].star() * gain(a, b)

        for sign, a, b, c in product((-1, 1), COUNTS, COUNTS, COUNTS):
            start, via, end = (self.lines[sign, k] for k in (a, b, c))
            for multiplier in (gain, phased):
                u = start.at(X)
                middle = start.send(u, via, multiplier(a, b))
                direct = start.send(u, end, multiplier(a, c))
                self.assertEqual(via.send(middle, end, multiplier(b, c)), direct)
                other = start.send(start.at(Y), end, multiplier(a, c))
                self.assertEqual(pair(direct, other), pair(u, start.at(Y)))
            if a != c:
                self.assertNotEqual(phased(a, c), gain(a, c))

    def test_single_sign_error_escapes_both_diagonals(self):
        for sign in (-1, 1):
            left, right = self.lines[sign, 1], self.lines[sign, 7]
            u, v = left.at(X), left.at(Y)
            p = left.send(u, right, gain(1, 7))
            wrong = left.send(v, right, -1*gain(1, 7))
            self.assertEqual(pair(p, p), pair(u, u))
            self.assertEqual(pair(wrong, wrong), pair(v, v))
            self.assertNotEqual(pair(p, wrong), pair(u, v))
            self.assertEqual(pair(p, wrong), -1*pair(u, v))


if __name__ == "__main__":
    unittest.main()
