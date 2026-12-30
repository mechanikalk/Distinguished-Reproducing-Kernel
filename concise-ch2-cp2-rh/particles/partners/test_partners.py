"""Independent exact examples and mutations of the recorded dependency graph."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_partners as check


# Represent the imaginary part separately so every operation on this
# grid uses just integers or fractions.
class Scalar:
    def __init__(self, real, imag=0):
        self.real, self.imag = real, imag

    def conjugate(self):
        return Scalar(self.real, -self.imag)

    def __eq__(self, other):
        return self.real == other.real and self.imag == other.imag

    def __neg__(self):
        return Scalar(-self.real, -self.imag)

    def __add__(self, other):
        return Scalar(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        return Scalar(self.real*other.real-self.imag*other.imag,
                      self.real*other.imag+self.imag*other.real)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert 0 <= n <= 3
        return Scalar(1) if n == 0 else self*self**(n-1)

    def __bool__(self):
        return bool(self.real or self.imag)


I = Scalar(0, 1)


def pair(x, y):
    return x[0]*y[0].conjugate() + x[1]*y[1].conjugate()


def rotate(x, a):
    return (-a*x[1].conjugate(), a*x[0].conjugate())


def compact(x, y):
    return (1+pair(x, y))**3


def partner_denominator(x, y):
    # Compare the denominators exactly, including the zero convention.
    return (1-pair(x, y))**3


# For F(x,y) = sum c[k] x^(j-k) y^k, solve G(J(x,y)) = F(x,y)*.
# The input action is J(x,y) = a(-y*,x*), with a of unit norm.
def partner(c, phase):
    j = len(c)-1
    return tuple((-1)**(j-k) * v.conjugate() * phase.conjugate()**j
                 for k, v in enumerate(reversed(c)))


def evaluate(c, point):
    x, y = point
    return sum(v * x**(len(c)-1-k) * y**k for k, v in enumerate(c))


class PartnerTests(unittest.TestCase):
    phases = (Scalar(1), Scalar(-1), I, -I, Scalar(F(3, 5), F(4, 5)))
    points = ((0, 0), (1, 0), (0, 1), (I, -1), (Scalar(1, 2), Scalar(-3, 1)))

    def test_transport_and_phase(self):
        for j in range(4):
            c = tuple(Scalar(k+2, 2*k-1) for k in range(j+1))
            for a in self.phases:
                d = partner(c, a)
                self.assertEqual(partner(d, a), tuple((-1)**j * v for v in c))
                self.assertEqual(partner(c, Scalar(1)), tuple(a**j * v for v in d))
                for x in self.points:
                    self.assertEqual(evaluate(d, rotate(x, a)), evaluate(c, x).conjugate())

    def test_blank_first_sum(self):
        for j in (0, 2):
            for a in self.phases:
                c = (I,) + (Scalar(0),)*j
                d = partner(c, a)
                for sign in (-1, 1):
                    x = tuple(p+sign*q for p, q in zip(c, d))
                    f = partner(x, a)
                    first = tuple(p+q for p, q in zip(x, f))
                    second = tuple(I*p+(-I)*q for p, q in zip(x, f))
                    self.assertEqual(partner(first, a), first)
                    self.assertEqual(partner(second, a), second)
                    if any(x):
                        self.assertTrue(any(first) or any(second))

    def test_odd_pairs_on_each_coordinate(self):
        for j in (1, 3):
            for k in range(j+1):
                c = tuple(Scalar(int(k == m)) for m in range(j+1))
                for a in self.phases:
                    d = partner(c, a)
                    self.assertFalse(d[k])
                    self.assertTrue(d[j-k])
                    self.assertEqual(partner(d, a), tuple(-v for v in c))

    def test_turn_and_gain(self):
        for j in range(4):
            u = I**j
            self.assertEqual(u.conjugate() == u, j in (0, 2))
            self.assertEqual(u.conjugate() == -u, j in (1, 3))
            self.assertEqual(u*u, (-1)**j)
            b = F(2-j, 2)
            self.assertEqual(2*b+j, 2)
        self.assertEqual(sum((j+1)*F(2-j, 2) for j in range(4)), 0)

    def test_reversal_alone_has_another_square(self):
        # Coordinate conjugation reverses the pairing but misses a unit cell.
        def flip(x):
            return tuple(v.conjugate() for v in x)
        for x in self.points:
            self.assertEqual(flip(flip(x)), x)
            for y in self.points:
                self.assertEqual(pair(flip(y), flip(x)), pair(x, y))
        x = (1, 0)
        self.assertNotEqual(compact(x, flip(x)), 1)
        self.assertNotEqual(partner_denominator(x, flip(x)), 1)


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "chosen partner"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("double", "particle_reverse_square"), ("parity", "particle_partner_odd"),
                            ("parity", "particle_partner_even"), ("odd", "particle_partner_no_minus"),
                            ("global", "particle_reverse_global"), ("phase", "particle_power_gain"),
                            ("resolution", "particle_partner_labels"), ("return", "particle_grade_parity")):
            with self.subTest(start=start, lost=lost):
                n, target = check.NS + "particle_partner_" + start, check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_missing_critical_comparison(self):
        n = check.PUBLIC
        comparison = check.NS + "particle_calibration"
        self.assertIn(comparison, self.data[n][3])
        reached = {v.rsplit(".", 1)[-1] for v in check.lock.closure(self.data, comparison)}
        self.assertTrue({"graph_null_line", "graph_line_witness"} <= reached)
        data = {**self.data, n: list(self.data[n])}
        data[n][3] = [v for v in data[n][3] if v != comparison]
        with self.assertRaisesRegex(ValueError, "Missing dependency"):
            check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("PartnerRead", "PowerSpace"), ("SectionRatio", "PartnerRead"),
                              ("particle_partner_span", "particle_reverse_square"),
                              ("particle_partner_double", "particle_partner_sign"),
                              ("particle_partner_even", "particle_partner_odd"),
                              ("particle_partner_sign", "particle_grade_parity")):
            with self.subTest(component=start, injected=target):
                n, bad = check.NS + start, check.NS + target
                self.assertIn(bad, self.data)
                self.assertNotIn(bad, check.lock.closure(self.data, n))
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [*data[n][3], bad]
                with self.assertRaises(ValueError):
                    check.selection(data)


if __name__ == "__main__":
    unittest.main()
