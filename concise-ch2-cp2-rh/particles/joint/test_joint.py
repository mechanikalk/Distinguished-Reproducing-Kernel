"""Exact joint response examples and mutations of the dependency graph."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_joint as check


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


def frame(x, c, s):
    a, b = x
    return c*a + s*b, c*b - s*a


def motion(x, c, s, u, v):
    a, b = frame(x, c, s)
    return frame((u*a, v*b), c, -s)


def value(x, i, j):
    return power(x[0], i) * power(x[1], j)


FRAMES = ((ONE, ZERO), (ZERO, ONE), (Scalar(Fraction(3, 5)), Scalar(Fraction(4, 5))))
ORDERS = tuple((d-j, j) for d in range(4) for j in range(d+1))


class JointTests(unittest.TestCase):
    def test_classify_all_diagonal_pairs(self):
        four = {(0, 2), (1, 1), (2, -1), (3, -2)}
        six = four | {(2, 2), (3, 1)}
        for u, v in product((U, V), repeat=2):
            cells = {}
            for i, j in ORDERS:
                factor = value((u, v), i, j)
                p = factor + factor.star()
                self.assertEqual(p.b, 0)
                cells.setdefault((i+j, p.a), []).append((i, j))
            self.assertEqual(set(cells), four if u == v else six)
            self.assertEqual(cells.get((2, 2), []), [] if u == v else [(1, 1)])
            self.assertEqual(sum(map(len, cells.values())), 10)

    def test_transport_and_exchange(self):
        for (c, s), x, (u, v) in product(FRAMES, POINTS, product((U, V), repeat=2)):
            y = motion(x, c, s, u, v)
            z = motion(x, c, s, u.star(), v.star())
            self.assertEqual(tuple(a+b for a, b in zip(y, z)), x)
            self.assertEqual(motion(y, c, s, u.star(), v.star()), x)
            for i, j in ORDERS:
                gain = value((u, v), i, j)
                read = value(frame(x, c, s), i, j)
                first = value(frame(y, c, s), i, j)
                second = value(frame(z, c, s), i, j)
                self.assertEqual(first, gain*read)
                self.assertEqual(first+second, (gain+gain.star())*read)

    def test_recover_unordered_pair_from_fixed_quadratics(self):
        # In the split case the fixed product has coefficients
        # (-cs, c²-s², cs). Compare its line by all two by two minors.
        records = []
        for (c, s), (u, v) in product(FRAMES, product((U, V), repeat=2)):
            line = None if u == v else (-c*s, c*c-s*s, c*s)
            matrices = {tuple(motion(x, c, s, a, b) for x in ((ONE, ZERO), (ZERO, ONE)))
                        for a, b in ((u, v), (u.star(), v.star()))}
            self.assertEqual(len(matrices), 2)
            records.append((line, matrices))
        for (a, p), (b, q) in product(records, repeat=2):
            if a is None or b is None:
                same = a is b
            else:
                same = all(a[i]*b[j] == a[j]*b[i] for i, j in product(range(3), repeat=2))
            self.assertEqual(same, p == q)

    def test_joint_response_does_not_determine_a_ray(self):
        # Two nonproportional quadratics pass both of the same equations.
        def readings(x):
            a, b = x
            return a*a, a*a-b*b
        self.assertEqual(readings((ONE, ZERO)), (ONE, ONE))
        self.assertEqual(readings((ZERO, ONE)), (ZERO, -ONE))
        for x in POINTS:
            for f, y, z in zip(readings(x), readings(shift(x)), readings(shift(x, True))):
                self.assertEqual(y+z, -f)
            scaled = tuple((ONE+U)*a for a in x)
            self.assertEqual(readings(scaled), tuple(power(ONE+U, 2)*a for a in readings(x)))

    def test_quarter_turn_characters_and_exchange(self):
        # Exploratory reference-frame test. Exponents are residues for
        # the recovered whole and transverse quarter turns on A^i B^j.
        characters = {((i+j) % 4, j % 4): (i, j) for i, j in ORDERS}
        self.assertEqual(len(characters), len(ORDERS))
        exchange = {}
        responses = {}
        for i, j in characters.values():
            orbit = frozenset(((i, j), (j, i)))
            phase = value((U, V), i, j)
            cell = i+j, phase+phase.star()
            exchange.setdefault(orbit, set()).add((i, j))
            responses.setdefault(cell, set()).add((i, j))
        self.assertCountEqual(exchange.values(), responses.values())
        self.assertEqual(sorted(map(len, exchange.values())), [1, 1, 2, 2, 2, 2])

    def test_critical_phases(self):
        for u in (U, V):
            self.assertEqual(u + u.star(), ONE)
            self.assertEqual(u * u.star(), ONE)
            gap = u - u.star()
            self.assertEqual(gap*gap.star(), Scalar(3))
            self.assertEqual(power(u, 3), -ONE)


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
        for start, lost in (("return", "particle_factor_gap"), ("return", "particle_joint_critical"),
                            ("critical", "graph_null_line"), ("critical", "graph_line_witness"),
                            ("census", "thermal_census_shape"), ("census", "particle_atoms"),
                            ("decompose", "particle_joint_unique"), ("split", "particle_direct_sum"),
                            ("only", "particle_joint_power"), ("power", "particle_joint_inherit"),
                            ("cases", "particle_joint_four"), ("cases", "particle_joint_six"),
                            ("alternative", "particle_joint_product"), ("branch", "particle_joint_eigen"),
                            ("recover", "particle_joint_alternative"), ("recover", "particle_joint_pair"),
                            ("model", "particle_joint_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_joint_" + start
                target = check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("JointMode", "JointWitnesses"), ("JointMode", "MotionGain"),
                              ("JointMode", "ResolvedLine"), ("JointMode", "SixthPair"),
                              ("JointParts", "particle_joint_reference"),
                              ("particle_joint_split", "particle_joint_only"),
                              ("particle_joint_only", "JointParts"),
                              ("particle_joint_alternative", "JointMode"),
                              ("particle_joint_recover", "particle_joint_align"),
                              ("particle_joint_critical", "particle_joint_cases")):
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
