"""Exact two-input checks and mutations of the coupling proof graph."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_coupling as check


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


def power(x, degree):
    y = ONE
    for _ in range(degree):
        y = x*y
    return y


PHASES = tuple(power(U, j) for j in range(6))
ROOTS = {w for w in PHASES if power(w, 3) == ONE}


def move(x, a, b, swap):
    y = x[::-1] if swap else x
    return a*y[0], b*y[1]


def read(x, j, i):
    return power(x[0], j-i)*power(x[1], i)


E, F, X = (ONE, ZERO), (ZERO, ONE), (ONE, ONE)


def quadr(values, y):
    a, b, c = values
    u, v = y
    return a*u*u + b*u*v + c*v*v


def table(rows, x, y):
    return x[0]*quadr(rows[0], y) + x[1]*quadr(rows[1], y)


def restrict(rows):
    (a, i, j), (u, v, d) = rows
    return a, i+u, j+v, d


def lift(coeff, i, j):
    a, b, c, d = coeff
    return (a, i, j), (b-i, c-j, d)


class CouplingTests(unittest.TestCase):
    def test_joint_test(self):
        # Check all bidegrees in the recovered compact range. Each individual
        # constraint leaves extra cases. Use the same cube root on both slots.
        orders = set(product(range(4), repeat=2))
        central = {(i, j) for i, j in orders
                   if all(power(s, i)*power(s, j) == ONE for s in ROOTS)}
        square = {(i, j) for i, j in orders if i > 0 and 2*i <= 3}
        self.assertEqual(square & central, {(1, 2)})
        self.assertIn((2, 1), central - square)
        self.assertIn((1, 1), square - central)
        for s in ROOTS - {ONE}:
            self.assertEqual([j for j in range(4) if power(s, j) == s], [1])
            self.assertEqual([j for j in range(4) if power(s, j) == s*s], [2])

    def test_six_independent_entries(self):
        for data in product((ZERO, U, ONE), repeat=6):
            a, j, h, k, d, m = data
            rows = (a, h-a-j, j), (k, m-k-d, d)
            self.assertEqual(tuple(table(rows, x, y) for x in (E, F) for y in (E, F, X)), data)

    def test_same_first_weight(self):
        for index in (0, 1):
            for s in PHASES:
                for i in range(3):
                    for y in (E, F, X):
                        # The first and second arguments are moved independently here.
                        x = X
                        v = x[index]*read(y, 2, i)
                        self.assertEqual(move(x, ONE, s, False)[index]*read(y, 2, i),
                                         power(s, index)*v)
                        self.assertEqual(x[index]*read(move(y, ONE, s, False), 2, i),
                                         power(s, i)*v)

    def test_exact_fiber(self):
        for coeff in product((ZERO, ONE, V), repeat=4):
            found = set()
            for i, j in product((ZERO, U, ONE), repeat=2):
                rows = lift(coeff, i, j)
                self.assertEqual(restrict(rows), coeff)
                found.add(rows)
                for x in (E, F, X, (V, ONE+U)):
                    self.assertEqual(table(rows, x, x),
                                     sum((a*read(x, 3, n) for n, a in enumerate(coeff)), ZERO))
            self.assertEqual(len(found), 9)
        for data in product((ZERO, ONE, U), repeat=6):
            rows = data[:3], data[3:]
            self.assertEqual(lift(restrict(rows), data[1], data[2]), rows)

    def test_hidden_line(self):
        for a, b in product((ZERO, ONE, U, V), repeat=2):
            rows = lift((ZERO,)*4, a, b)
            for x, y in product((E, F, X, (ONE, U)), repeat=2):
                area = x[0]*y[1] - x[1]*y[0]
                self.assertEqual(table(rows, x, y), area*(a*y[0]+b*y[1]))
            self.assertEqual(table(rows, E, F), b)
            self.assertEqual(table(rows, F, E), -a)

    def test_diagonal_agreement_after_second_motion(self):
        # The two independent zero diagonal readings suffice. Requiring
        # agreement only on the axes would allow distinct diagonal phases.
        samples = [lift((ZERO,)*4, a, b) for a, b in [(ONE, ZERO), (ZERO, ONE)]]
        for a, b, swap in product(PHASES, PHASES, (False, True)):
            def holds(points):
                return all(table(rows, x, move(x, a, b, swap)) == ZERO
                           for x in points for rows in samples)
            self.assertEqual(holds((E, F)), not swap)
            self.assertEqual(holds((E, F, X)), not swap and a == b)
            self.assertEqual(holds(POINTS), not swap and a == b)

    def test_equal_diagonal_distinct_tables(self):
        for i in (0, 1):
            for x in POINTS:
                self.assertEqual(x[0]*read(x, 2, i+1), x[1]*read(x, 2, i))
            self.assertNotEqual(E[0]*read(X, 2, i+1), E[1]*read(X, 2, i))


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
        for start, lost in (("return", "particle_factor_gap"), ("return", "particle_four_atoms"),
                            ("basis", "particle_center_classify"), ("basis", "particle_composition_gain"),
                            ("select", "particle_square_exact"), ("select", "particle_coupling_inverse"),
                            ("orders", "particle_law_unique"), ("overlap", "particle_factor_divide"),
                            ("six", "particle_coupling_three"), ("weight", "particle_line_ratio"),
                            ("coeff", "particle_coupling_shift"), ("recover", "particle_chart_unique"),
                            ("rigid", "particle_coupling_scalar"), ("rigid", "particle_coupling_transport"),
                            ("lift", "particle_coupling_recover"), ("model", "particle_coupling_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_coupling_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                target = matches[0]
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("Coupling", "CrossEvaluation"), ("Coupling", "OuterReading"),
                              ("PreservesDiagonal", "OuterReading"), ("Coupling", "AxisWeight"), ("Coupling", "SectionChart"),
                              ("particle_coupling_basis", "Coupling"),
                              ("particle_coupling_select", "particle_coupling_three"),
                              ("particle_coupling_orders", "particle_center_roots"),
                              ("particle_coupling_three", "CrossEvaluation"),
                              ("particle_coupling_weight", "particle_coupling_six"),
                              ("particle_coupling_lift", "particle_coupling_overlap")):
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
