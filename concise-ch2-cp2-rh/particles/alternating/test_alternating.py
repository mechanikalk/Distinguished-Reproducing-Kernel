"""Finite exact checks of the alternating package and mutations of its proof graph."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_alternating as check


@dataclass(frozen=True)
class Scalar:
    """Gaussian rational arithmetic for the quarter-turn checks."""
    a: Fraction
    b: Fraction = 0

    def __add__(self, other):
        return Scalar(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Scalar(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Scalar(self.a*other.a - self.b*other.b, self.a*other.b + self.b*other.a)

    def star(self):
        return Scalar(self.a, -self.b)


ZERO, ONE, I = Scalar(0), Scalar(1), Scalar(0, 1)
PHASES = (ONE, I, -ONE, -I)
O, E, F, X = (ZERO, ZERO), (ONE, ZERO), (ZERO, ONE), (ONE, ONE)
POINTS = (O, E, F, X, (ONE, -ONE), (I, ONE+I), (ONE-I, I))


def linear(z, y):
    return z[0]*y[0] + z[1]*y[1]


def area(x, y):
    return x[0]*y[1] - x[1]*y[0]


def lift(z, x, y):
    return area(x, y)*linear(z, y)


def table(data, x, y):
    a, b, c, d, h, k = data
    u, v = y
    return x[0]*(a*u*u+b*u*v+c*v*v) + x[1]*(d*u*u+h*u*v+k*v*v)


def moves():
    # Each matrix is given by its two columns.
    for a, b in product(PHASES, repeat=2):
        yield (a, ZERO), (ZERO, b)
        yield (ZERO, a), (b, ZERO)
    c, s = Scalar(Fraction(3, 5)), Scalar(Fraction(4, 5))
    yield (c, s), (-I*s, I*c)


def move(matrix, x):
    u, v = matrix
    return x[0]*u[0]+x[1]*v[0], x[0]*u[1]+x[1]*v[1]


def reading(j, i):
    return i - Fraction(j, 3)


class AlternatingTests(unittest.TestCase):
    def test_diagonal_criterion(self):
        # Start with independent coefficients. The signed frame readings
        # recover the two linear coefficients precisely on the zero diagonal.
        found = set()
        grid = (ZERO, ONE, -ONE)
        for data in product(grid, repeat=6):
            z = -table(data, F, E), table(data, E, F)
            diagonal = all(table(data, x, x) == ZERO for x in POINTS)
            factored = all(table(data, x, y) == lift(z, x, y)
                           for x in (E, F) for y in (E, F, X))
            self.assertEqual(diagonal, factored)
            if diagonal:
                self.assertNotIn(z, found)
                found.add(z)
        self.assertEqual(found, set(product(grid, repeat=2)))

    def test_incomplete_diagonal(self):
        # x0*y1*(y0-y1) is invisible at three diagonal tests.
        data = ZERO, ONE, -ONE, ZERO, ZERO, ZERO
        for x in (E, F, X):
            self.assertEqual(table(data, x, x), ZERO)
        x = ONE, -ONE
        self.assertNotEqual(table(data, x, x), ZERO)
        # A pure cube evades both off-diagonal frame readings.
        cube = (ONE,) + (ZERO,)*5
        self.assertEqual((table(cube, F, E), table(cube, E, F)), O)
        self.assertNotEqual(table(cube, E, E), ZERO)

    def test_area_product(self):
        for p, q in product((ZERO, ONE, I, ONE-I), repeat=2):
            z = p, q
            data = ZERO, p, q, -p, -q, ZERO
            self.assertEqual((-lift(z, F, E), lift(z, E, F)), z)
            self.assertEqual(any(lift(z, x, y) != ZERO for x, y in product(POINTS, repeat=2)),
                             z != O)
            for x, y in product(POINTS, repeat=2):
                self.assertEqual(table(data, x, y), lift(z, x, y))
                self.assertEqual(lift(z, x, x), ZERO)
        self.assertEqual(lift(E, F, E), -ONE)
        self.assertEqual(lift(E, E, F), ZERO)

    def test_exchange_obstruction(self):
        # For every nonzero sampled coupling, equal values on the right
        # would have to give distinct values on the left under a fixed gain.
        for data in product((ZERO, ONE, I), repeat=6):
            if data == (ZERO,)*6:
                continue
            x, y = next((x, y) for x in (E, F) for y in (E, F, X) if table(data, x, y) != ZERO)
            opposite = -x[0], -x[1]
            self.assertEqual(table(data, y, x), table(data, y, opposite))
            self.assertNotEqual(table(data, x, y), table(data, opposite, y))

    def test_simultaneous_gain(self):
        for matrix in moves():
            d = area(*matrix)
            self.assertEqual(d*d.star(), ONE)
            moved = {x: move(matrix, x) for x in POINTS}
            for x, y in product(POINTS, repeat=2):
                self.assertEqual(area(moved[x], moved[y]), d*area(x, y))
            for z in (O, E, F, X, (ONE, -ONE), (I, ONE)):
                for h in (*PHASES, ZERO):
                    first = all(linear(z, moved[y]) == h*linear(z, y) for y in POINTS)
                    joint = all(lift(z, moved[x], moved[y]) == d*h*lift(z, x, y)
                                for x in (E, F) for y in POINTS)
                    self.assertEqual(first, joint, (matrix, z, h))

    def test_joint_motion_needed(self):
        axis = E, (ZERO, I)
        self.assertEqual(linear(E, move(axis, E)), linear(E, E))
        self.assertNotEqual(lift(E, move(axis, F), move(axis, E)), lift(E, F, E))
        self.assertEqual(lift(E, X, X), ZERO)
        self.assertNotEqual(lift(E, X, move(axis, X)), ZERO)
        self.assertNotEqual(lift(E, move(axis, X), X), ZERO)
        # The mixed linear form gives incompatible gains at the two witnesses.
        self.assertEqual(lift(X, move(axis, F), move(axis, E)), -I)
        self.assertEqual(lift(X, move(axis, E), move(axis, F)), I*I)
        self.assertNotEqual(I, I*I)

    def test_order_weights_and_readings(self):
        scalar = (I, ZERO), (ZERO, I)
        axis = E, (ZERO, I)
        def orders(z, matrix):
            return [i for i, h in enumerate(PHASES)
                    if all(lift(z, move(matrix, x), move(matrix, y)) == h*lift(z, x, y)
                           for x, y in product(POINTS, repeat=2))]
        self.assertEqual(orders(O, axis), [0, 1, 2, 3])
        self.assertEqual(orders(X, axis), [])
        self.assertEqual(orders(X, scalar), [3])
        before, after = [], []
        for z in (E, F):
            j, = orders(z, scalar)
            k, = orders(z, axis)
            i, = [i for i, h in enumerate(PHASES)
                  if all(linear(z, move(axis, y)) == h*linear(z, y) for y in POINTS)]
            self.assertEqual((j, k), (3, i+1))
            before.append(reading(1, i))
            after.append(reading(j, k))
            self.assertEqual(after[-1]-before[-1], Fraction(1, 3))
            self.assertNotEqual(reading(j, i), after[-1])
            self.assertNotEqual(reading(1, k), after[-1])
        self.assertEqual(before, [Fraction(-1, 3), Fraction(2, 3)])
        self.assertEqual(after, [0, 1])
        self.assertEqual(after, [a + before[0] + before[1] for a in before])
        self.assertEqual(after[1]-after[0], before[1]-before[0])
        # The unit gap alone also accepts translating both primitive marks.
        translated = [a + 1 for a in before]
        trial = [a + translated[0] + translated[1] for a in translated]
        self.assertEqual(trial[1]-trial[0], 1)
        self.assertNotEqual(trial, after)

    def test_hidden_center(self):
        # Reuse exact sixth-root arithmetic from the two-input tests.
        from test_coupling import PHASES as units, ONE as one, ZERO as zero
        e, f, x = (one, zero), (zero, one), (one, one)
        roots = {a for a in units if a*a*a == one}
        self.assertEqual(len(roots), 3)
        probes = tuple(product((e, f), (e, f, x)))
        kept = [set(), set()]
        for a, b in product(units, repeat=2):
            for matrix in (((a, zero), (zero, b)), ((zero, a), (b, zero))):
                for i, z in enumerate((e, f)):
                    if all(lift(z, move(matrix, u), move(matrix, v)) == lift(z, u, v)
                           for u, v in probes):
                        kept[i].add(matrix)
        common = kept[0] & kept[1]
        self.assertEqual(common, {((a, zero), (zero, a)) for a in roots})
        self.assertTrue(common < kept[0] and common < kept[1])

    def test_same_weight_ratio(self):
        for z, other in ((E, F), (F, E)):
            for scale in (ZERO, I, ONE+I):
                w = scale*z[0], scale*z[1]
                for x, y in product(POINTS, repeat=2):
                    self.assertEqual(lift(w, x, y), scale*lift(z, x, y))
            # Distinct weights have different zero sets.
            self.assertEqual(lift(z, z, other), ZERO)
            self.assertNotEqual(lift(other, z, other), ZERO)


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_alternating_return")
        self.assertEqual(check.MODEL, check.NS + "particle_alternating_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed joint gain"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_alternating_gain", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("gain", "particle_alternating_area"),
                            ("model", "particle_alternating_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_alternating_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("AreaProduct", "JointWeight"), ("JointGain", "AreaProduct"),
                              ("particle_alternating_force", "Coupling")):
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
