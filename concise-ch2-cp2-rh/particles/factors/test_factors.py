"""Exact illustrations in a quadratic ring, plus mutations of the recorded proof graph."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_factors as check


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
UNITS = (ONE, U, -V, -ONE, -U, V)
POINTS = tuple(product((ZERO, ONE, -ONE, U, V, ONE+U), repeat=2))


def pair(x, y):
    return x[0]*y[0].star() + x[1]*y[1].star()


def act(x, a, b, swap=False):
    r, s = a*x[0], b*x[1]
    return (s, r) if swap else (r, s)


def displacement(x, y):
    return x[0]-y[0], x[1]-y[1]


def mixed(x):
    return x[0]*x[1]


class MotionTests(unittest.TestCase):
    def test_product_and_displacement(self):
        passing = set()
        for a, b, swap in product(UNITS, UNITS, (False, True)):
            observed = [act(x, a, b, swap) for x in POINTS]
            preserves = all(mixed(x) == mixed(y) for x, y in zip(POINTS, observed))
            self.assertEqual(preserves, a*b == ONE)
            if preserves:
                d = [displacement(x, y) for x, y in zip(POINTS, observed)]
                if all(pair(x, x) == pair(z, z) for x, z in zip(POINTS, d)):
                    passing.add((a, b, swap))
                    self.assertTrue(all(act(z, a, b, swap) == x for x, z in zip(POINTS, d)))
                    self.assertTrue(all(mixed(z) == mixed(x) for x, z in zip(POINTS, d)))
        self.assertEqual(passing, {(U, V, False), (V, U, False)})

    def test_exact_period(self):
        for x in POINTS:
            if x == (ZERO, ZERO):
                continue
            for a, b in product((U, V), repeat=2):
                y = x
                for step in range(1, 7):
                    y = act(y, a, b)
                    self.assertEqual(y == x, step == 6)
                    if step == 3:
                        self.assertEqual(y, (-x[0], -x[1]))

    def test_critical_gap(self):
        for a in UNITS:
            b = a.star()
            self.assertEqual(a*b, ONE)
            critical = a+b == ONE
            self.assertEqual(critical, a in (U, V))
            if critical:
                self.assertEqual((a-b)*(a-b).star(), Scalar(3))
                self.assertEqual(ONE-a, b)
        # The gap alone admits the opposite sign of the trace.
        self.assertEqual((V-U)*(V-U).star(), Scalar(3))
        self.assertEqual((-U)+(-V), -ONE)

    def test_repeated_and_oblique_factors(self):
        p, q = Scalar(Fraction(3, 5)), Scalar(Fraction(4, 5))
        self.assertEqual(p*p + q*q, ONE)
        for a, b in ((U, V), (V, U)):
            for second in ((ONE, ZERO), (ZERO, ONE), (p, q)):
                def read(x):
                    return x[0]*pair(x, second)
                self.assertEqual(all(read(x) == read(act(x, a, b)) for x in POINTS),
                                 second == (ZERO, ONE))
                for x in POINTS:
                    for phase in UNITS:
                        self.assertEqual((phase*x[0])*(phase.star()*pair(x, second)), read(x))

    def test_centering_and_odd_orders(self):
        for c in (ZERO, ONE, U):
            for x in POINTS:
                y = act(x, U, V)
                self.assertEqual(c+mixed(y), c+mixed(x))
        for i, j in ((1, 0), (0, 1), (2, 1), (1, 2), (3, 0), (0, 3)):
            def term(x):
                out = ONE
                for r in [x[0]]*i + [x[1]]*j:
                    out = out*r
                return out
            for x in POINTS:
                self.assertEqual(term((-x[0], -x[1])), -term(x))

    def test_oblique_trace(self):
        # A further test on explicit coordinates. No Lean proof uses this computation.
        def oblique(x):
            return x[0]*(x[0]+x[1])
        for x in POINTS:
            trace = oblique(act(x, U, V)) + oblique(act(x, V, U))
            self.assertEqual(trace + oblique(x), Scalar(3)*mixed(x))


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
        for start, lost in (("exact", "particle_factor_cancel"), ("exact", "particle_factor_axis"),
                            ("select", "particle_factor_exchange"), ("select", "particle_factor_eigen"),
                            ("select", "particle_factor_inverse"), ("period", "particle_factor_three"),
                            ("complete", "particle_factor_unique"), ("complete", "particle_factor_apart"),
                            ("complete", "particle_factor_sum"), ("realize", "particle_factor_scale"),
                            ("recover", "particle_factor_centered"), ("all", "particle_factor_divide"),
                            ("all", "particle_factor_normalize"), ("even", "particle_factor_even_ray"),
                            ("agreement", "particle_product_thermal"), ("agreement", "particle_pair_keep"),
                            ("gap", "particle_reversal"), ("variable", "particle_factor_translate"),
                            ("return", "particle_factor_examples"), ("return", "particle_factor_variable")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_factor_" + start
                target = check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_missing_critical_comparison(self):
        n = check.NS + "particle_factor_critical"
        for edge in ("graph_null_line", "graph_line_witness"):
            target = check.NS + edge
            self.assertIn(target, self.data[n][3])
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if v != target]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("SplitMotion", "SixthPair"), ("SplitMotion", "MotionGain"),
                              ("SplitMotion", "SectionProduct"), ("SplitMotion", "PairResolution"),
                              ("SplitMotion", "FrameZeros"), ("SplitMotion", "KeepsPartnerLine"),
                              ("particle_factor_inverse", "SectionProduct"),
                              ("particle_factor_period", "SixthPair"),
                              ("particle_factor_exact", "SplitMotion"),
                              ("particle_factor_select", "particle_factor_realize"),
                              ("particle_factor_all", "SplitMotion"),
                              ("particle_factor_even", "SectionProduct"),
                              ("particle_factor_recover", "particle_factor_examples")):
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
