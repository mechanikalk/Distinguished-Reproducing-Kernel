"""Exact scalar examples and corruption tests for the square criterion."""
from fractions import Fraction as F
import gzip
from itertools import product as tuples
import json
import unittest

import check_squares as check
from test_partners import Scalar, I, partner, evaluate, rotate, pair


def squared(coeff):
    result = [Scalar(0)] * (2*len(coeff)-1)
    for i, a in enumerate(coeff):
        for j, b in enumerate(coeff):
            result[i+j] = result[i+j]+a*b
    return result


def norm(z):
    return z*z.conjugate()


class SquareTests(unittest.TestCase):
    zero, one = Scalar(0), Scalar(1)
    phases = (one, I, -I, Scalar(F(3, 5), F(4, 5)))
    e, f = (one, zero), (zero, one)
    d = Scalar(F(1, 2), F(-1, 2))
    units = (e, f, (d, d), (I, zero), (Scalar(F(3, 5)), Scalar(F(4, 5))))
    points = (*units, (0, 0), (1+I, 3-I), (-I, -1))

    def test_shift_and_square_support(self):
        for a, b, c, d in tuples((self.zero, self.one, -I, 2+I), repeat=4):
            high = squared((a, b, c, d))[4:]
            self.assertEqual(high, squared((self.zero, b, c, d))[4:])
            self.assertEqual(any(high), bool(c or d))

    def test_opposite_square_samples(self):
        for b, c, d in tuples((self.zero, self.one, -I, 1+I), repeat=3):
            # The even coefficient after cancelling the common square.
            values = [u*c*c + (b+u*d)**2 for u in (self.one, -self.one, I, -I)]
            self.assertEqual(all(v == values[0] for v in values), not (c or d))
            for s in self.phases:
                u = s*s
                z, y = u*c+s*(b+u*d), u*c+(-s)*(b+u*d)
                self.assertEqual(z*z+y*y, 2*u*(u*c*c+(b+u*d)**2))

    def test_quarter_turn_required_for_cancellation(self):
        # Looking at s^2 = 1 and -1 alone would miss this cubic.
        b, c, d = self.one, 1+I, -I
        def value(u):
            return u*c*c + (b+u*d)**2
        self.assertEqual(value(self.one), value(-self.one))
        self.assertNotEqual(value(self.one), value(I))

    def test_one_common_input_measures_the_label(self):
        for u, phase in tuples(self.points, self.phases):
            f = tuple(z.conjugate() for z in u)
            g = partner(f, phase)
            for x in self.units:
                self.assertEqual(norm(evaluate(f, x))+norm(evaluate(g, x)), pair(u, u))
            for x, y in tuples(self.points, repeat=2):
                read = evaluate(f, x)*evaluate(f, y).conjugate()+evaluate(g, x)*evaluate(g, y).conjugate()
                self.assertEqual(read, pair(u, u)*pair(x, y))

    def test_same_unit_comparison_different_global_result(self):
        for phase in self.phases:
            for j in (1, 2):
                f = (self.one,) + (self.zero,)*j
                g = partner(f, phase)
                self.assertEqual(evaluate(f, self.e), 1)
                self.assertEqual(evaluate(g, self.e), 0)
                self.assertEqual(evaluate(f, (0, 0)), 0)
                p = (self.d, self.d)
                hit = norm(evaluate(f, p))+norm(evaluate(g, p))
                self.assertEqual(hit == 1, j == 1)
                self.assertEqual(hit, 1 if j == 1 else F(1, 2))

    def test_exact_pair_motion(self):
        for phase in self.phases:
            for u in self.units:
                v = rotate(u, phase)
                def move(x):
                    return pair(x, u), pair(x, v)
                self.assertEqual(move(u), self.e)
                self.assertEqual(move(v), self.f)
                for x, y in tuples(self.points, repeat=2):
                    self.assertEqual(pair(move(x), move(y)), pair(x, y))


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
        for start, lost in (("sample", "particle_square_even"), ("sample", "particle_ray_factor"),
                            ("slope", "turn_exists"), ("ray", "rr_root"), ("ray", "particle_square_slope"),
                            ("linear", "particle_square_blank"), ("linear", "particle_components"),
                            ("exact", "particle_product_make"), ("affine", "particle_square_center_unique"),
                            ("diagonal", "particle_reverse_frame"), ("diagonal", "particle_partner_onto"),
                            ("resolution", "particle_square_diagonal"), ("exchange", "particle_pair_order"),
                            ("motion", "frame_action_unique"), ("complete", "particle_partner_unique"),
                            ("return", "particle_primitive_gain"), ("return", "particle_square_outside")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_square_" + start
                target = (check.JOINT if lost == "rr_root" else check.NS) + lost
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
        for start, target in (("particle_square_ray", "OperatorGain"), ("particle_square_ray", "PowerSpace"),
                              ("particle_square_linear", "particle_primitive_label"),
                              ("particle_square_center", "particle_square_linear"),
                              ("particle_square_diagonal", "particle_partner_resolution"),
                              ("particle_square_affine", "particle_square_exchange"),
                              ("particle_square_motion", "particle_square_diagonal"),
                              ("particle_square_example", "particle_square_outside")):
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
