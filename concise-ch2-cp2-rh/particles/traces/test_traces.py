"""Exact orbit checks and mutations of the trace proof graph."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_traces as check


@dataclass(frozen=True)
class Scalar:
    """a + b u with u² = u − 1, without floating point angles."""
    a: Fraction
    b: Fraction = 0

    def __add__(self, other):
        return Scalar(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Scalar(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Scalar(self.a*other.a - self.b*other.b,
                      self.a*other.b + self.b*other.a + self.b*other.b)

    def star(self):
        return Scalar(self.a + self.b, -self.b)


ZERO, ONE, U = Scalar(0), Scalar(1), Scalar(0, 1)
V = U.star()
POINTS = tuple(product((ZERO, ONE, -ONE, U, V, ONE+U), repeat=2))


def shift(x, reverse=False):
    return (V*x[0], U*x[1]) if reverse else (U*x[0], V*x[1])


def power(x, degree):
    y = ONE
    for _ in range(degree):
        y = x*y
    return y


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def times(n, a):
    return tuple(n*x for x in a)


def trace(a):
    return plus(a[1:]+a[:1], a[-1:]+a[:-1])


def parts(a):
    opposite = a[3:]+a[:3]
    out = {}
    for sign in (1, -1):
        signed = times(Fraction(1, 2), plus(a, times(sign, opposite)))
        first = times(Fraction(1, 3), plus(signed, times(sign, trace(signed))))
        out[2*sign] = first
        out[-sign] = plus(signed, times(-1, first))
    return out


class OrbitTests(unittest.TestCase):
    def test_all_six_slots(self):
        # Six independent unit inputs test the full linear operator.
        for j in range(6):
            a = tuple(Fraction(i == j) for i in range(6))
            projections = parts(a)
            self.assertEqual(set(projections), {-2, -1, 1, 2})
            total = (0,)*6
            for gain, value in projections.items():
                total = plus(total, value)
                self.assertEqual(trace(value), times(gain, value))
                self.assertEqual(parts(value)[gain], value)
                for other, second in parts(value).items():
                    if other != gain:
                        self.assertEqual(second, (0,)*6)
            self.assertEqual(total, a)

    def test_reversing_orbit(self):
        a = (2, -3, 7, 2, 4, 13)
        for gain, value in parts(a).items():
            self.assertEqual(parts(a[::-1])[gain], value[::-1])

    def test_exact_monomial_responses(self):
        table = ((2,), (1, 1), (-1, 2, -1), (-2, 1, 1, -2))
        for j, row in enumerate(table):
            for n, expected in enumerate(row):
                def read(x):
                    return power(x[0], j-n)*power(x[1], n)
                self.assertEqual(read((ONE, ONE)), ONE)
                for x in POINTS:
                    self.assertEqual(read(shift(x))+read(shift(x, True)), Scalar(expected)*read(x))

    def test_oblique_recovery(self):
        def read(x):
            return x[0]*(x[0]+x[1])

        def result(x):
            return read(shift(x))+read(shift(x, True))

        self.assertEqual(result((ONE, ZERO)), -ONE)
        self.assertEqual(result((ONE, ONE)), ONE)
        for x in POINTS:
            self.assertEqual(Scalar(Fraction(1, 3))*(read(x)+result(x)), x[0]*x[1])

    def test_trace_cannot_separate_cubes(self):
        def cube(x, j):
            return power(x[j], 3)

        self.assertNotEqual(cube((ONE, ZERO), 0), cube((ONE, ZERO), 1))
        for x in POINTS:
            for j in range(2):
                self.assertEqual(cube(shift(x), j), -cube(x, j))
                self.assertEqual(cube(shift(x, True), j), -cube(x, j))

    def test_distinct_motion_gains_same_trace(self):
        self.assertNotEqual(U, V)
        self.assertEqual(U+V, ONE)
        self.assertEqual(U*V, ONE)
        self.assertEqual((U-V)*(U-V).star(), Scalar(3))
        self.assertEqual(power(U, 3), power(V, 3))
        self.assertEqual(power(U, 3), -ONE)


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
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "required particle"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("return", "particle_factor_gap"), ("return", "thermal_census_shape"),
                            ("all", "particle_factor_inverse"), ("all", "particle_trace_parts_unique"),
                            ("parts_unique", "particle_trace_sign"), ("parts_unique", "particle_trace_unique"),
                            ("choice", "particle_trace_cancel"), ("inherit", "particle_trace_cancel"),
                            ("move", "particle_factor_three"), ("split", "particle_trace_residual"),
                            ("restrict", "particle_trace_choice"), ("restrict", "particle_trace_inherit"),
                            ("realize", "particle_factor_complete"), ("realize", "particle_trace_oblique"),
                            ("realize", "particle_trace_extract"), ("realize", "particle_trace_exact"),
                            ("model", "particle_trace_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_trace_" + start
                target = check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("TraceGain", "PowerSpace"), ("TraceGain", "MotionGain"),
                              ("TraceGain", "SectionProduct"), ("TraceGain", "SplitMotion"),
                              ("TraceParts", "SectionGain"), ("TraceParts", "AxisWeight"),
                              ("particle_trace_only", "particle_trace_lines"),
                              ("particle_trace_all", "particle_line_ten"),
                              ("particle_trace_parts", "particle_trace_sign"),
                              ("particle_trace_extract", "particle_trace_realize")):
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
