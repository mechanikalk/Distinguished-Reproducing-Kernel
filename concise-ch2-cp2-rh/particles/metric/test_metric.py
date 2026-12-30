"""Exact quadratic pairing checks and mutations of the metric proof graph."""
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_metric as check
from test_coupling import E, F, ONE, PHASES, POINTS, Scalar, U, V, X, ZERO, move, power, quadr
from test_cyclic import AA, AB, BB, D, DELTA, GRID, ORBIT, evaluate, linear, pull


HALF = Scalar(Fraction(1, 2))
THREE, SIX = Scalar(3), Scalar(6)
BASIS = AA, AB, BB
SECTIONS = tuple(product(GRID, repeat=3))


def inner(x, y):
    return linear(x, tuple(v.star() for v in y))


def quadratic_part(z):
    # Average the two signs to remove both odd degrees, then subtract the constant.
    return HALF*(power(ONE+z, 3) + power(ONE-z, 3)) - ONE


def column(y):
    i, j, k = (quadratic_part(inner(x, y)) for x in (E, X, F))
    return i, j-i-k, k


COLUMNS = tuple(map(column, ORBIT))
GRAM = tuple(zip(*map(evaluate, COLUMNS)))


def solve(values):
    # Sum the three equations first. Subtracting the common term then
    # leaves the difference of a diagonal and an off-diagonal entry.
    diag, off, _ = GRAM[0]
    total = sum(values, ZERO)*Scalar(Fraction(1, (diag+off+off).a))
    return tuple((v-off*total)*Scalar(Fraction(1, (diag-off).a)) for v in values)


def combine(coeff, columns):
    return tuple(linear(coeff, row) for row in zip(*columns))


def pair(h, g):
    # Expand only the first section. A column against g reads g(y)*.
    return inner(solve(evaluate(h)), evaluate(g))


class MetricTests(unittest.TestCase):
    def test_quadratic_component(self):
        self.assertEqual((U.star(), U*V, U*U, U*U*U), (V, ONE, U-ONE, -ONE))
        self.assertEqual(len(set(PHASES)), 6)
        for y in POINTS:
            col = column(y)
            for x in POINTS:
                z = inner(x, y)
                value = quadratic_part(z)
                self.assertEqual(value, THREE*z*z)
                self.assertEqual(value, quadr(col, x))
                self.assertEqual(value.star(), quadratic_part(inner(y, x)))

    def test_gram_and_inverse(self):
        expected = tuple(tuple(Scalar(12 if i == j else 3) for j in range(3)) for i in range(3))
        self.assertEqual(GRAM, expected)
        inverse = tuple(map(solve, BASIS))
        self.assertEqual(inverse, tuple(tuple(Scalar(Fraction(5 if i == j else -1, 54))
                                              for j in range(3)) for i in range(3)))
        self.assertEqual(tuple(combine(v, GRAM) for v in inverse), BASIS)
        self.assertEqual(tuple(combine(v, inverse) for v in GRAM), BASIS)
        self.assertEqual(tuple(combine(v, COLUMNS) for v in inverse), DELTA)
        self.assertEqual(tuple(tuple(pair(h, g) for g in DELTA) for h in DELTA), inverse)
        for h in SECTIONS:
            self.assertEqual(combine(solve(evaluate(h)), COLUMNS), h)

    def test_reproduction_and_conjugacy(self):
        for h in SECTIONS:
            for y in (E, F, *ORBIT, (U, ONE+V)):
                self.assertEqual(pair(h, column(y)), quadr(h, y))
                self.assertEqual(pair(column(y), h), quadr(h, y).star())
            for g in (*BASIS, (V, U, ONE)):
                self.assertEqual(pair(h, g).star(), pair(g, h))
            g = (V, U, ONE)
            mixture = tuple(U*x+y for x, y in zip(h, g))
            self.assertEqual(pair(mixture, h), U*pair(h, h)+pair(g, h))
            self.assertEqual(pair(h, mixture), V*pair(h, h)+pair(h, g))
        self.assertNotEqual(pair((U, ONE, ZERO), AA), pair(AA, (U, ONE, ZERO)))

    def test_norm_and_mean(self):
        self.assertEqual(combine((ONE, ONE, ONE), COLUMNS), tuple(Scalar(18)*v for v in AB))
        self.assertEqual(SIX*pair(AB, AB), ONE)
        for h in SECTIONS:
            i, j, k = h
            norm = pair(h, h)
            self.assertEqual(SIX*norm, Scalar(2)*(i*i.star()+k*k.star()) + j*j.star())
            self.assertEqual(norm.star(), norm)
            self.assertEqual(norm == ZERO, h == (ZERO,)*3)
            self.assertGreaterEqual(norm.a, 0)
            self.assertEqual(SIX*pair(h, AB), j)
            self.assertEqual(SIX*pair(h, AB), D*sum(evaluate(h), ZERO))
            self.assertEqual(pair(h, AB), j*pair(AB, AB))

    def test_orthogonal_axes(self):
        axes = column(E), AB, column(F)
        norms = THREE, Scalar(Fraction(1, 6)), THREE
        for i, h in enumerate(axes):
            for j, g in enumerate(axes):
                self.assertEqual(pair(h, g), norms[i] if i == j else ZERO)
            for x in POINTS:
                gain = (U*U, ONE, V*V)[i]
                self.assertEqual(quadr(h, move(x, U, V, False)), gain*quadr(h, x))
        # One motion has diagonal gains here and cycles the response basis.
        for x in POINTS:
            for i, h in enumerate(DELTA):
                self.assertEqual(quadr(DELTA[(i+1) % 3], move(x, U, V, False)), quadr(h, x))

    def test_motion_invariance(self):
        # Include motions that do not preserve the three original probes.
        for a, b in ((U, V), (ONE, U), (U, U)):
            for x, y in product(ORBIT, POINTS):
                self.assertEqual(inner(move(x, a, b, False), move(y, a, b, False)), inner(x, y))
            for h in SECTIONS:
                g = (V, U, ONE)
                self.assertEqual(pair(pull(h, a, b), pull(g, a, b)), pair(h, g))
                self.assertEqual(pair(h[::-1], g[::-1]), pair(h, g))
        self.assertNotEqual(pair(pull(AB, U, U), AB), pair(AB, AB))

    def test_wrong_metrics(self):
        # Pointwise disjoint delta readings do not make the sections orthogonal.
        h, g, _ = DELTA
        self.assertEqual(inner(evaluate(h), evaluate(g)), ZERO)
        self.assertEqual(pair(h, g), Scalar(Fraction(-1, 54)))
        self.assertNotEqual(GRAM[0][1], ZERO)
        diagonal_only = tuple(v*Scalar(Fraction(1, 12)) for v in evaluate(h))
        self.assertNotEqual(combine(diagonal_only, COLUMNS), h)
        # Omitting the cubic factor would preserve conjugacy but lose reproduction.
        reduced = tuple(D*v for v in column(X))
        self.assertEqual(pair(AB, reduced), D)
        self.assertNotEqual(pair(AB, reduced), quadr(AB, X))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_metric_return")
        self.assertEqual(check.MODEL, check.NS + "particle_metric_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed pairing"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_metric_hermitian", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("hermitian", "particle_metric_right_sum"),
                            ("model", "particle_metric_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_metric_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("ColumnPair", "particle_metric_lift"), ("QuadraticColumn", "ColumnPair")):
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
