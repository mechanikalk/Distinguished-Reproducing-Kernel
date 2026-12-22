"""Exact arithmetic controls and mutations of the recorded proof dependencies."""
from fractions import Fraction as F
import gzip
from itertools import product as tuples
import json
import unittest

import check_diagonal as check
from test_partners import Scalar, I, pair, compact


Z, U = Scalar(0), Scalar(1)
UNIT_TESTS = [(U, Z), (Z, U), (U, U), (U, I)]
POINTS = UNIT_TESTS + [(Z, Z), (1+I, -I), (Scalar(F(3, 5)), Scalar(F(4, 5)))]


def norm(x):
    return pair(x, x)


class DiagonalTests(unittest.TestCase):
    def test_phase_cancellation(self):
        # No division, rounding, or asymptotic comparison.
        coeffs = [(Z, Z), (U, Z), (U, I), (I, 1-I), (1+I, -U)]
        for b, c, d in tuples(coeffs, repeat=3):
            def sample(a):
                return tuple(a*x + a**2*y + a**3*z for x, y, z in zip(b, c, d))
            for s, u in [(U, 1), (1+I, 2), (Scalar(2, 1), 5)]:
                total = sum(norm(sample(p*s)) for p in [U, -U, I, -I])
                self.assertEqual(total, 4*u*(norm(b) + u*norm(c) + u*u*norm(d)))
            self.assertEqual(norm(b)+norm(c)+norm(d) == norm(b)+2*norm(c)+4*norm(d),
                             c == d == (Z, Z))

    def test_affine_and_single_radius(self):
        # The constant pair passes on the unit shell and fails at zero.
        constant = (U, Z)
        self.assertEqual(norm(constant), norm((Z, U)))
        self.assertNotEqual(norm(constant), norm((Z, Z)))
        # A pure cubic on one ray passes all unit phases there.
        for t in (U, -U, I, -I):
            self.assertEqual(norm((t**3, Z)), norm((t, Z)))
        self.assertNotEqual(norm(((1+I)**3, Z)), norm((1+I, Z)))

    def test_basis_checks_do_not_suffice(self):
        square = lambda x: (x[0]**2, x[1]**2)
        for x in [(Z, Z), (U, Z), (Z, U)]:
            self.assertEqual(compact(square(x), square(x)), compact(x, x))
        x = POINTS[-1]
        self.assertNotEqual(compact(square(x), square(x)), compact(x, x))

    def test_frame_and_cells(self):
        grid = list(tuples([Z, U, -U, I, -I, 1+I], repeat=2)) + [POINTS[-1], (-POINTS[-1][1], POINTS[-1][0])]
        successes = 0
        for a, b in tuples(grid, repeat=2):
            def read(x):
                return pair(x, a), pair(x, b)
            frame = norm(a) == norm(b) == U and pair(a, b) == Z
            diagonal = all(norm(read(x)) == norm(x) for x in UNIT_TESTS)
            self.assertEqual(diagonal, frame)
            self.assertEqual(all(compact(read(x), read(x)) == compact(x, x) for x in POINTS), frame)
            if frame:
                successes += 1
                for x, y in tuples(POINTS, repeat=2):
                    self.assertEqual(pair(read(x), read(y)), pair(x, y))
                    self.assertEqual(compact(read(x), read(y)), compact(x, y))
        self.assertGreater(successes, 32)

    def test_outside_the_span(self):
        read = lambda x: (x[0].conjugate(), x[1])
        for x in POINTS:
            self.assertEqual(compact(x, x), compact(read(x), read(x)))
        x, y = (I, Z), (U, Z)
        self.assertEqual(pair(x, y), I)
        self.assertEqual(pair(read(x), read(y)), -I)
        self.assertNotEqual(compact(x, y), compact(read(x), read(y)))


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
        for start, lost in (("odd", "particle_diagonal_opposite"), ("average", "particle_diagonal_turn"),
                            ("average", "particle_diagonal_odd"), ("ray", "particle_diagonal_radius"),
                            ("linear", "particle_diagonal_ray"), ("linear", "particle_diagonal_coeff"),
                            ("basis", "particle_frame_resolves"), ("exact", "particle_diagonal_flip"),
                            ("kernel", "particle_diagonal_unwrap"), ("kernel", "particle_diagonal_exact"),
                            ("outside", "particle_power_gain"), ("closure", "particle_partner_resolution"),
                            ("return", "particle_primitive_gain"), ("return", "particle_diagonal_single"),
                            ("return", "particle_diagonal_outside"), ("return", "particle_square_motion")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_diagonal_" + start
                target = check.NS + lost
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
        for start, target in (("JointNorm", "PowerSpace"), ("DiagonalPair", "SectionSpan"),
                              ("DiagonalPair", "PairResolution"), ("DiagonalPair", "PartnerRead"),
                              ("particle_diagonal_ray", "OperatorGain"),
                              ("particle_diagonal_linear", "particle_primitive_label"),
                              ("particle_diagonal_basis", "particle_diagonal_linear"),
                              ("particle_diagonal_exact", "particle_square_exact"),
                              ("particle_diagonal_single", "particle_diagonal_exact"),
                              ("particle_diagonal_cube", "PairResolution")):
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
