"""Exact central action checks and mutations of the cubic proof graph."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
from itertools import permutations, product
import json
import unittest

import check_center as check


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


class CenterTests(unittest.TestCase):
    def test_permutations(self):
        for factors in product((ZERO, ONE, U, V, ONE+U), repeat=3):
            values = {z for a, b, c in permutations(factors) for z in ((a*b)*c, a*(b*c))}
            self.assertEqual(len(values), 1)

    def test_joint_stabilizer(self):
        # These finite checks include diagonal motions and axis interchanges.
        # The Lean proof ranges over every table action.
        pure, mixed, all_four = set(), set(), set()
        for act in product(PHASES, PHASES, (False, True)):
            test = [all(read(move(x, *act), 3, i) == read(x, 3, i)
                        for x in POINTS) for i in range(4)]
            if test[0]:
                pure.add(act)
            if test[1]:
                mixed.add(act)
            if all(test):
                all_four.add(act)
        self.assertEqual(len(ROOTS), 3)
        self.assertEqual(all_four, {(a, a, False) for a in ROOTS})
        self.assertEqual(pure & mixed, all_four)
        self.assertTrue(all_four < pure)
        self.assertTrue(all_four < mixed)

    def test_orbit(self):
        for x in POINTS:
            orbit = {move(x, s, s, False) for s in ROOTS}
            self.assertEqual(len(orbit), 1 if x == (ZERO, ZERO) else 3)
            for i in range(4):
                self.assertEqual({read(y, 3, i) for y in orbit}, {read(x, 3, i)})

    def test_fixed_sections(self):
        for w in ROOTS - {ONE}:
            for coeff in product((ZERO, ONE, U, -ONE), repeat=4):
                def evaluate(a):
                    return sum((c*power(a, j) for j, c in enumerate(coeff)), ZERO)
                fixed = all(evaluate(w*x) == evaluate(x) for x in PHASES)
                self.assertEqual(fixed, coeff[1] == coeff[2] == ZERO)

    def test_fractional_displacement(self):
        for w in ROOTS - {ONE}:
            for j in range(4):
                for i in range(j+1):
                    q = (j-i)*Fraction(-1, 3) + i*Fraction(2, 3)
                    self.assertEqual(3*(i-q), j)
                    h = power(w, j)
                    self.assertEqual(h == w, q+Fraction(1, 3) == i)
                    self.assertEqual(h == w*w, q+Fraction(2, 3) == i)
                    self.assertEqual(h == ONE, q == i or q+1 == i)
                    for x in POINTS:
                        self.assertEqual(read(move(x, w, w, False), j, i), h*read(x, j, i))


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
        for start, lost in (("return", "particle_factor_gap"), ("return", "particle_third_balance"),
                            ("frame", "particle_composition_select"), ("frame", "particle_center_classify"),
                            ("force", "particle_factor_unique"), ("force", "particle_center_axis"),
                            ("fixed", "particle_law_unique"), ("order", "particle_reassociate"),
                            ("classify", "particle_center_suffices"), ("roots", "sixth_odd"),
                            ("character", "particle_line_domain"), ("offset", "am_assoc"),
                            ("model", "particle_center_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_center_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                target = matches[0]
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("particle_center_force", "particle_center_roots"),
                              ("particle_center_force", "particle_center_suffices"),
                              ("particle_center_roots", "CensusGain"),
                              ("particle_center_suffices", "particle_center_force"),
                              ("particle_center_order", "SixthPair"),
                              ("particle_center_fixed", "ProductReading"),
                              ("particle_center_offset", "MotionGain"),
                              ("particle_center_character", "particle_center_offset")):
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
