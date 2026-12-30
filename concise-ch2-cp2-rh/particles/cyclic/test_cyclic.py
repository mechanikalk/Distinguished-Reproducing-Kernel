"""Exact quadratic orbit checks and mutations of the cyclic proof graph."""
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_cyclic as check
from test_coupling import E, F, ONE, PHASES, POINTS, Scalar, U, V, X, ZERO, move, power, quadr, table


M, N = U*U, V*V
D = Scalar(Fraction(1, 3))
GRID = (ZERO, ONE, -ONE, U, V)
AA, AB, BB = (ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)


def forward(x):
    return move(x, U, V, False)


def inverse(x):
    return move(x, V, U, False)


ORBIT = X, forward(X), inverse(X)
DELTA = (D, D, D), (D*N, D, D*M), (D*M, D, D*N)


def evaluate(coeff):
    return tuple(quadr(coeff, x) for x in ORBIT)


def recover(values):
    x, y, z = values
    return D*(x+N*y+M*z), D*(x+y+z), D*(x+M*y+N*z)


def pull(coeff, a, b):
    i, j, k = coeff
    return i*a*a, j*a*b, k*b*b


def linear(weights, coeff):
    return sum((a*b for a, b in zip(weights, coeff)), ZERO)


class CyclicTests(unittest.TestCase):
    def test_motion_and_sign(self):
        self.assertEqual(ORBIT, ((ONE, ONE), (U, V), (V, U)))
        self.assertEqual((U+V, U*V), (ONE, ONE))
        self.assertEqual((M+N, M*N, M*M, N*N), (-ONE, ONE, N, M))
        for x in POINTS:
            y, z = forward(x), inverse(x)
            self.assertEqual((y[0]+z[0], y[1]+z[1]), x)
            self.assertEqual(inverse(y), x)
            self.assertEqual(forward(z), x)
            self.assertEqual(forward(y), (-z[0], -z[1]))
            self.assertEqual(forward(forward(y)), (-x[0], -x[1]))
        # The points themselves need six steps.
        self.assertNotEqual(forward(ORBIT[1]), ORBIT[2])
        self.assertEqual(len({move(X, power(U, j), power(V, j), False) for j in range(6)}), 6)

    def test_both_inverses(self):
        self.assertEqual(tuple(map(evaluate, (AA, AB, BB))),
                         ((ONE, M, N), (ONE, ONE, ONE), (ONE, N, M)))
        for data in product(GRID, repeat=3):
            self.assertEqual(recover(evaluate(data)), data)
            self.assertEqual(evaluate(recover(data)), data)
            x, y, z = evaluate(data)
            self.assertEqual(D*(x+y+z), data[1])
            self.assertEqual(evaluate(pull(data, U, V)), (y, z, x))
            self.assertEqual(evaluate(pull(data, V, U)), (z, x, y))
            self.assertEqual(recover((x, z, y)), data[::-1])
            for point in (E, F, X, (U, ONE+V)):
                values = tuple(quadr(h, point) for h in DELTA)
                self.assertEqual(linear((x, y, z), values), quadr(data, point))

    def test_delta_and_sum(self):
        self.assertEqual(tuple(map(evaluate, DELTA)), (AA, AB, BB))
        self.assertEqual(tuple(sum(column, ZERO) for column in zip(*DELTA)), AB)
        for index, h in enumerate(DELTA):
            other = DELTA[(index+1) % 3]
            for p in POINTS:
                self.assertEqual(quadr(h, p), quadr(other, forward(p)))
        for p in POINTS:
            self.assertEqual(sum((quadr(h, p) for h in DELTA), ZERO), p[0]*p[1])
        self.assertEqual(evaluate((ONE, ONE, ONE)), (Scalar(3), ZERO, ZERO))
        self.assertNotEqual(evaluate((ONE, ONE, ONE)), AA)
        self.assertNotEqual(evaluate(DELTA[0]), evaluate(pull(DELTA[0], U, V)))

    def test_loss_of_information(self):
        # Omitting any one probe loses the corresponding section.
        for i, h in enumerate(DELTA):
            values = evaluate(h)
            self.assertTrue(all(v == ZERO for j, v in enumerate(values) if j != i))
            self.assertNotEqual(values[i], ZERO)
        # Complementary scalar motions still sum to the identity but
        # the two outer coefficients can no longer be distinguished.
        collapsed = X, move(X, U, U, False), move(X, V, V, False)
        self.assertTrue(all(quadr(AA, p) == quadr(BB, p) for p in collapsed))
        self.assertNotEqual(quadr(AA, E), quadr(BB, E))
        # Outside the quadratic space a constant passes the same probes as AB.
        self.assertEqual(evaluate(AB), (ONE,)*3)
        self.assertNotEqual(quadr(AB, E), ONE)

    def test_weights_and_mixtures(self):
        for i, h in enumerate((AA, AB, BB)):
            for phase, x in product(PHASES, POINTS):
                self.assertEqual(quadr(h, move(x, ONE, phase, False)), power(phase, i)*quadr(h, x))
                self.assertEqual(quadr(h, forward(x)), (M, ONE, N)[i]*quadr(h, x))
        # The sum of the two square modes has one trace but two motion gains.
        mixed = (ONE, ZERO, ONE)
        for x in POINTS:
            self.assertEqual(quadr(mixed, forward(x)) + quadr(mixed, inverse(x)), -quadr(mixed, x))
        self.assertEqual((quadr(mixed, E), quadr(mixed, F)), (ONE, ONE))
        self.assertNotEqual(quadr(mixed, forward(E)), quadr(mixed, forward(F)))
        for h in (*DELTA, mixed):
            self.assertFalse(any(pull(h, ONE, U) == tuple(s*c for c in h) for s in PHASES))
        for h in product(GRID, repeat=3):
            fixed = all(quadr(h, forward(x)) == quadr(h, x) for x in POINTS)
            self.assertEqual(fixed, len(set(evaluate(h))) == 1)
            self.assertEqual(fixed, h[0] == h[2] == ZERO)

    def test_fixed_first_weight(self):
        blank = (ZERO,)*3
        for index in (0, 1):
            for values in product((ZERO, ONE, U), repeat=3):
                h = recover(values)
                rows = (h, blank) if index == 0 else (blank, h)
                triple = tuple(table(rows, X, y) for y in ORBIT)
                self.assertEqual(triple, values)
                self.assertEqual(recover(triple), rows[index])
                for x, y in product((E, F, X), ORBIT):
                    v = table(rows, x, y)
                    self.assertEqual(v, x[index]*quadr(h, y))
                    self.assertEqual(table(rows, move(x, ONE, U, False), y), power(U, index)*v)
            for j, h in enumerate(DELTA):
                other = DELTA[(j+1) % 3]
                for x, y in product((E, F, X), ORBIT):
                    self.assertEqual(x[index]*quadr(other, forward(y)), x[index]*quadr(h, y))
        # Without a fixed first weight two tables agree on every probe.
        left, right = (AB, blank), (blank, AB)
        self.assertTrue(all(table(left, X, y) == table(right, X, y) for y in POINTS))
        self.assertNotEqual(table(left, E, X), table(right, E, X))
        # A nonzero mixture can even have three blank readings.
        hidden = AB, tuple(-v for v in AB)
        self.assertEqual(tuple(table(hidden, X, y) for y in ORBIT), blank)
        self.assertEqual(table(hidden, E, X), ONE)
        self.assertNotEqual(table(hidden, move(X, ONE, U, False), X), ZERO)

    def test_invariant_assignment(self):
        # Check linear assignments on the three coefficient basis vectors.
        # The middle coefficient survives R. The shared scalar U acts by M
        # on every quadratic and removes that last nonzero assignment.
        basis = AA, AB, BB
        def invariant(weights, a, b):
            return all(linear(weights, pull(h, a, b)) == linear(weights, h) for h in basis)
        kept = {w for w in product(GRID, repeat=3) if invariant(w, U, V)}
        self.assertEqual(kept, {(ZERO, c, ZERO) for c in GRID})
        self.assertEqual({w for w in kept if invariant(w, U, U)}, {(ZERO,)*3})
        self.assertEqual(linear(AB, pull(AB, U, U)), M)
        self.assertNotEqual(M, ONE)
        # The scalar quarter-turn from the alternating checks gives the
        # obstruction directly, even for an assignment with no additivity.
        from test_alternating import I, ONE as one, ZERO as zero
        for h in product((one, zero, I), repeat=3):
            self.assertEqual(pull(h, I, I), tuple(-v for v in h))
        self.assertEqual([v for v in (zero, one, I, one+I) if v == -v], [zero])


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_cyclic_return")
        self.assertEqual(check.MODEL, check.NS + "particle_cyclic_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed orbit"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_cyclic_recover", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("recover", "particle_cyclic_edges"),
                            ("unique", "particle_cyclic_recover"),
                            ("model", "particle_cyclic_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_cyclic_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        prefix = check.NS + "particle_cyclic_"
        for start, target in (("unique", "seed"), ("scalar", "unique")):
            with self.subTest(component=start, injected=target):
                n, bad = prefix + start, prefix + target
                self.assertIn(bad, self.data)
                self.assertNotIn(bad, check.lock.closure(self.data, n))
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [*data[n][3], bad]
                with self.assertRaises(ValueError):
                    check.selection(data)


if __name__ == "__main__":
    unittest.main()
