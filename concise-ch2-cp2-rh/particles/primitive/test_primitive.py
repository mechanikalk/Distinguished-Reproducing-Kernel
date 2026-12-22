"""Independent exact examples and mutations of the recorded dependency graph."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_primitive as check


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
        assert n == 3
        return self*self*self


I = Scalar(0, 1)


def pair(x, y):
    return x[0]*y[0].conjugate() + x[1]*y[1].conjugate()


def rotate(x, a):
    return (-a*x[1].conjugate(), a*x[0].conjugate())


def scale(a, x):
    return (a*x[0], a*x[1])


def compact(x, y):
    return (1+pair(x, y))**3


def partner_denominator(x, y):
    # Compare the denominators exactly, including the zero convention.
    return (1-pair(x, y))**3


class ReadingTests(unittest.TestCase):
    def test_all_comparisons_in_a_changed_frame(self):
        u = (F(3, 5), F(4, 5))
        v = (F(-4, 5), F(3, 5))
        probes = ((0, 0), (1, 0), (0, 1), u, v, (F(2, 7), F(-5, 6)))
        for x in probes:
            for y in probes:
                px = (pair(x, u), pair(x, v))
                py = (pair(y, u), pair(y, v))
                self.assertEqual(pair(px, py), pair(x, y))
                self.assertEqual(compact(px, py), compact(x, y))
                self.assertEqual(partner_denominator(px, py), partner_denominator(x, y))
        self.assertEqual(pair(u, v), 0)
        self.assertEqual(pair(u, u), 1)
        self.assertEqual(pair(v, v), 1)
        self.assertNotEqual(pair((1, 0), u)**2, 1)
        self.assertNotEqual(pair((1, 0), u)**2 * 2, 1)

    def test_unit_cells_cycle_and_phase(self):
        probes = ((0, 0), (1, 0), (0, 1), (I, -1), (Scalar(1, 2), Scalar(-3, 1)))
        for a in (1, -1, I, -I):
            for x in probes:
                u = rotate(x, a)
                self.assertEqual(compact(x, u), 1)
                self.assertEqual(partner_denominator(x, u), 1)
                self.assertEqual(rotate(u, a), scale(-1, x))
                self.assertEqual(rotate(scale(I, x), a), scale(-I, u))
                self.assertEqual(u, scale(a, rotate(x, 1)))
                for y in probes:
                    v = rotate(y, a)
                    self.assertEqual(pair(x, v), -pair(y, u))
                    self.assertEqual(compact(x, y), compact(v, u))
                    self.assertEqual(partner_denominator(x, y), partner_denominator(v, u))

    def test_reversal_and_unit_cells_are_different(self):
        # Coordinate conjugation reverses the pairing but squares to one.
        x, y = (1, 0), (I, -1)
        def star(p):
            return (p[0].conjugate(), p[1].conjugate())
        self.assertEqual(pair(star(y), star(x)), pair(x, y))
        self.assertEqual(star(star(x)), x)
        self.assertNotEqual(compact(x, star(x)), 1)
        # A point-dependent phase gives perpendicular partners but
        # spoils a comparison between two different labels.
        a, b = rotate(x, 1), rotate(y, I)
        self.assertEqual(pair(x, a), 0)
        self.assertEqual(pair(y, b), 0)
        self.assertNotEqual(compact(x, y), compact(b, a))
        self.assertNotEqual(partner_denominator(x, y), partner_denominator(b, a))

    def test_completion_detected_at_critical_shell(self):
        for j in (0, F(1, 2), 1, 2, 3, F(17, 6)):
            s = F(1)/(1+j)
            q = 1-s
            self.assertEqual(j == 1, 2*s == 1)
            self.assertEqual(j == 1, s-q/2 == F(1, 4))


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

    def test_missing_skew_identity(self):
        n = check.NS + "particle_reverse_square"
        target = check.NS + "particle_reverse_skew"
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
        for start, target in (("PairResolution", "PowerSpace"), ("JointReading", "PlaneFrame"),
                              ("ReverseReading", "Turn"),
                              ("particle_reverse_pair", "particle_reverse_exists"),
                              ("particle_resolution_labels", "PowerSpace")):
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
