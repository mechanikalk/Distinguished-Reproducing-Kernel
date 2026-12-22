"""Finite exact examples for the cyclic, exchange, partner and pairing tests."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import unittest
import gzip
import json

import check_tripod as check


@dataclass(frozen=True)
class Scalar:
    """a + b x + c y + d xy, with x² = −2 and y² = −3."""
    a: Fraction = 0
    b: Fraction = 0
    c: Fraction = 0
    d: Fraction = 0

    def __add__(self, z):
        return Scalar(self.a+z.a, self.b+z.b, self.c+z.c, self.d+z.d)

    def __neg__(self):
        return Scalar(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, z):
        a, b, c, d = self.a, self.b, self.c, self.d
        return Scalar(a*z.a - 2*b*z.b - 3*c*z.c + 6*d*z.d,
                      a*z.b + b*z.a - 3*(c*z.d + d*z.c),
                      a*z.c + c*z.a - 2*(b*z.d + d*z.b),
                      a*z.d + d*z.a + b*z.c + c*z.b)

    def star(self):
        return Scalar(self.a, -self.b, -self.c, self.d)


ZERO, ONE, TWO = Scalar(), Scalar(1), Scalar(2)
HALF, THIRD, SIXTH = (Scalar(Fraction(1, n)) for n in (2, 3, 6))
Q = Scalar(b=1)*HALF
U = (ONE + Scalar(c=1))*HALF
V = U.star()
THREE_D = ZERO, Scalar(3), ZERO
SAMPLES = {a + b*Q for a, b in product((ZERO, ONE, -ONE, U, V), repeat=2)}
SAMPLES.update((TWO*Q, -TWO*Q, -Q*U, -Q*V, U + (-V)))


def seed(c):
    return c, ONE, c


def read(h, a, b):
    return h[0]*a*a + h[1]*a*b + h[2]*b*b


def partner(h):
    return h[2].star(), -h[1].star(), h[0].star()


def negate(h):
    return tuple(-v for v in h)


def step(h, u=U, v=V):
    # Transport the section so that step(h)(u A, v B) = h(A, B).
    return v*v*h[0], h[1], u*u*h[2]


def orbit(h):
    return h, step(h), step(step(h))


def pair(h, g):
    # Squared lengths of A², AB and B² in the quadratic component.
    return sum((k*a*b.star() for k, a, b in zip((THIRD, SIXTH, THIRD), h, g)), ZERO)


def perpendicular(h):
    return all(pair(g, step(g)) == ZERO for g in orbit(h))


# A quadratic i A² + j AB + k B² defines a linear map through
#    det(Lx, x) = 2 H(x),     L(A,B) = (jA+2kB, -2iA-jB).
# These matrices are an independent diagnostic. No matrix enters Lean.
IDENTITY = ((ONE, ZERO), (ZERO, ONE))
BLANK = ((ZERO, ZERO), (ZERO, ZERO))


def matrix(h):
    i, j, k = h
    return ((j, TWO*k), (-TWO*i, -j))


def scale(c, a):
    return tuple(tuple(c*z for z in row) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(u, v)) for u, v in zip(a, b))


def matmul(a, b):
    return tuple(tuple(sum((x*y for x, y in zip(u, v)), ZERO)
                       for v in zip(*b)) for u in a)


def adjoint(a):
    return tuple(tuple(z.star() for z in row) for row in zip(*a))


class TripodTests(unittest.TestCase):
    def test_transport(self):
        self.assertEqual((U+V, U*V, U*U+V*V, U*U*U), (ONE, ONE, -ONE, -ONE))
        self.assertEqual((Q.star(), Q*Q), (-Q, -HALF))
        for c in SAMPLES:
            h, g, k = orbit(seed(c))
            self.assertEqual(step(k), h)
            self.assertEqual(step(h, V, U), k)
            self.assertEqual((h[::-1], g[::-1]), (h, k))
            self.assertEqual(tuple(sum(col, ZERO) for col in zip(h, g, k)), THREE_D)
            self.assertEqual(len({h, g, k}), 1 if c == ZERO else 3)

    def test_point_equations(self):
        for c in (Q, -Q, U, U*Q, ONE+Q):
            for h in orbit(seed(c)):
                for a, b in product((ZERO, ONE, U, Q), repeat=2):
                    value = read(h, a, b)
                    self.assertEqual(read(step(h), U*a, V*b), value)
                    self.assertEqual(read(partner(h), -b.star(), a.star()), value.star())

    def test_pairing(self):
        for c in SAMPLES:
            n = c*c.star()
            for h in orbit(seed(c)):
                self.assertEqual(Scalar(6)*pair(h, h), ONE + Scalar(4)*n)
                self.assertEqual(Scalar(6)*pair(h, step(h)), ONE + (-(TWO*n)))
                self.assertEqual(pair(step(h), h), pair(h, step(h)).star())
            self.assertEqual(perpendicular(seed(c)), TWO*n == ONE)

    def test_simultaneous_constraints(self):
        selected = set()
        for c in SAMPLES:
            h = seed(c)
            for g in orbit(h):
                self.assertEqual(partner(g) == negate(g), c.star() == -c)
            accepted = perpendicular(h) and partner(h) == negate(h)
            self.assertEqual(accepted, c*c == -HALF)
            if accepted:
                selected.add(c)
                self.assertEqual(TWO*pair(h, h), ONE)
        self.assertEqual(selected, {Q, -Q})

    def test_individual_constraints(self):
        h = seed(Q*U)
        self.assertTrue(perpendicular(h))
        self.assertNotEqual(partner(h), negate(h))
        h = seed(TWO*Q)
        self.assertEqual(partner(h), negate(h))
        self.assertFalse(perpendicular(h))
        # Dropping exchange admits a third orbit with the same total.
        phase = THIRD*(ONE + Scalar(4)*Q)
        self.assertEqual(phase*phase.star(), ONE)
        h = Q*phase, ONE, Q*phase.star()
        self.assertEqual(partner(h), negate(h))
        self.assertTrue(perpendicular(h))
        self.assertNotEqual(h[::-1], h)
        self.assertNotIn(h, orbit(seed(Q)) + orbit(seed(-Q)))
        self.assertEqual(tuple(sum(col, ZERO) for col in zip(*orbit(h))), THREE_D)

    def test_normalization(self):
        h = tuple(TWO*v for v in seed(Q))
        self.assertEqual(h[::-1], h)
        self.assertEqual(partner(h), negate(h))
        self.assertTrue(perpendicular(h))
        self.assertNotEqual(tuple(sum(col, ZERO) for col in zip(*orbit(h))), THREE_D)

    def test_map_from_the_quadratic(self):
        for c in SAMPLES:
            h = seed(c)
            lens = tuple(map(matrix, orbit(h)))
            t = lens[0]
            for a, b in ((ONE, ZERO), (ZERO, ONE), (ONE, ONE), (U, Q)):
                x, y = (row[0]*a+row[1]*b for row in t)
                self.assertEqual(x*b + (-(y*a)), TWO*read(h, a, b))
                for u, v in ((ONE, ZERO), (ZERO, ONE), (U, V), (Q, U)):
                    self.assertEqual(x*v + (-(y*u)) + read(h, a, b) + read(h, u, v),
                                     read(h, a+u, b+v))
            self.assertEqual(adjoint(t) == t, partner(h) == negate(h))
            for u, v in zip(lens, lens[1:] + lens[:1]):
                anti = add(matmul(u, v), matmul(v, u))
                self.assertEqual(anti, scale(TWO*(ONE+TWO*c*c), IDENTITY))
                self.assertEqual(anti == BLANK, c*c == -HALF)
                if adjoint(t) == t:
                    self.assertEqual(anti == BLANK, perpendicular(h))
                if c in (Q, -Q):
                    self.assertEqual(matmul(u, u), scale(Scalar(3), IDENTITY))
                    self.assertEqual(adjoint(u), u)

    def test_opposite_orientations(self):
        for h, g in zip(orbit(seed(Q)), orbit(seed(-Q))):
            self.assertNotEqual(h, g)
            # Negating the second coordinate exchanges orientations up to sign.
            self.assertEqual((h[0], -h[1], h[2]), negate(g))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_tripod_return")
        self.assertEqual(check.MODEL, check.NS + "particle_tripod_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed partner sign"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_tripod_split", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("split", "particle_tripod_probe"),
                            ("select", "particle_tripod_orthogonal"),
                            ("classify", "particle_tripod_phase"),
                            ("frame", "particle_metric_frame"),
                            ("model", "particle_tripod_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_tripod_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("CyclicAxis", "PartnerRead"),
                              ("CyclicAxis", "PlaneFit"),
                              ("particle_tripod_phase", "ColumnPair"),
                              ("particle_tripod_orthogonal", "particle_tripod_split")):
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
