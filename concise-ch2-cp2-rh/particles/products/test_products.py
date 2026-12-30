"""Exact Gaussian-rational examples and tests of the product audit."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_products as check
from test_partners import Scalar, I, partner, evaluate, pair, rotate
from test_orbits import mix


def product(u, v):
    a, b = (z.conjugate() for z in u)
    c, d = (z.conjugate() for z in v)
    return a*c, a*d+b*c, b*d


def proportional(p, q):
    # The examples use only nonzero sections. No division is needed.
    assert any(p) and any(q)
    return all(a*d == b*c for a, b in zip(p, q) for c, d in zip(p, q))


class ProductTests(unittest.TestCase):
    e, f = (Scalar(1), Scalar(0)), (Scalar(0), Scalar(1))
    phases = (Scalar(1), -I, I, Scalar(F(3, 5), F(4, 5)))
    a = Scalar(F(1, 2), F(-1, 2))
    tilt = (a, a)
    points = (e, f, tilt, (0, 0), (I, -1), (Scalar(1, 2), Scalar(-3, 1)))

    def test_unique_product_coefficients(self):
        for u in self.points:
            for v in self.points:
                coeff = product(u, v)
                for x in self.points:
                    self.assertEqual(evaluate(coeff, x), pair(x, u)*pair(x, v))
                p, q, r = coeff
                self.assertEqual(p, evaluate(coeff, self.e))
                self.assertEqual(r, evaluate(coeff, self.f))
                self.assertEqual(q, evaluate(coeff, (1, 1)) + (-p) + (-r))

    def test_individual_vs_joint(self):
        self.assertEqual(self.a*(1+I), 1)
        for u in (self.e, self.f, self.tilt):
            self.assertEqual(pair(u, u), 1)
            self.assertFalse(pair(u, rotate(u, I)))
        self.assertTrue(pair(self.e, self.tilt))
        self.assertTrue(pair(self.f, self.tilt))
        p = product(self.e, self.tilt)
        z, w = self.f, (Scalar(1), Scalar(-1))
        self.assertFalse(evaluate(p, z))
        self.assertFalse(evaluate(p, w))
        self.assertTrue(evaluate(p, tuple(x+y for x, y in zip(z, w))))

    def test_partner_phase_does_not_change_selection(self):
        units = (self.e, self.f, self.tilt, mix(self.e), mix(self.f), rotate(self.tilt, I))
        for u in units:
            for v in units:
                p = product(u, v)
                self.assertFalse(evaluate(p, rotate(u, I)))
                for phase in self.phases:
                    other = partner(p, phase)
                    self.assertEqual(proportional(p, other), not pair(u, v))
                    if not pair(u, v):
                        for a, b in zip(p, other):
                            self.assertEqual(a*a.conjugate(), b*b.conjugate())

    def test_transported_middle(self):
        for move in (lambda x: x, mix, lambda x: mix(x[::-1])):
            u, v = move(self.e), move(self.f)
            p = product(u, v)
            self.assertEqual(pair(u, v), 0)
            self.assertFalse(evaluate(p, u))
            self.assertFalse(evaluate(p, v))
            for x in self.points:
                self.assertEqual(evaluate(p, move(x)), x[0]*x[1])
                for phase in self.phases:
                    self.assertEqual(evaluate(p, move((x[0], phase*x[1]))),
                                     phase*evaluate(p, move(x)))

    def test_one_zero_alone_is_insufficient(self):
        for v in (self.e, self.tilt):
            p = product(self.e, v)
            self.assertFalse(evaluate(p, self.f))
            self.assertTrue(evaluate(p, self.e))
            self.assertFalse(proportional(p, partner(p, I)))

    def test_one_reversal_cannot_select_the_two_classes(self):
        # This mixed-order reading is its own partner for one reversal.
        # The constant fixes any proposed multiplier to 1 at the origin.
        def mixed(x):
            return 1 + I*x[0]*x[1]
        for x in self.points:
            self.assertEqual(mixed(rotate(x, Scalar(1))), mixed(x).conjugate())
        self.assertEqual(mixed(rotate((0, 0), I)), 1)
        self.assertNotEqual(mixed(rotate((1, 1), I)), mixed((1, 1)).conjugate())

    def test_nonsquare_quadratic_frame(self):
        # The two endpoints are not zero in the reference frame.
        # The forms x+i y and x-i y have perpendicular blank directions.
        p = (Scalar(1), Scalar(0), Scalar(1))
        a = Scalar(F(1, 2), F(1, 2))
        u, v = (a, I*a), (a, -I*a)
        self.assertEqual(pair(u, u), 1)
        self.assertEqual(pair(v, v), 1)
        self.assertEqual(pair(u, v), 0)
        self.assertEqual(evaluate(p, u), 0)
        self.assertEqual(evaluate(p, v), 0)
        self.assertEqual(evaluate(p, self.e), 1)
        self.assertEqual(evaluate(p, self.f), 1)
        self.assertTrue(proportional(p, product(u, v)))
        for phase in self.phases:
            self.assertTrue(proportional(p, partner(p, phase)))

    def test_gain_alone_is_insufficient(self):
        examples = [product(self.e, v) for v in (self.e, self.f, self.tilt)]
        for p in examples:
            for x in self.points:
                self.assertEqual(evaluate(p, (I*x[0], I*x[1])), -evaluate(p, x))
        self.assertEqual([proportional(p, partner(p, I)) for p in examples], [False, True, False])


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
        for start, lost in (("two", "particle_reverse_phase"), ("double", "particle_partner_odd"),
                            ("single", "particle_partner_parity"), ("double", "particle_product_turn"),
                            ("stable", "particle_product_even"), ("return", "particle_product_stable"),
                            ("selection", "particle_product_zero"), ("zero", "particle_product_unit_label"),
                            ("zero", "particle_product_root"), ("axis", "particle_block_complete"), ("same", "particle_line_ratio"),
                            ("class", "particle_product_split"), ("class", "particle_product_motion"),
                            ("thermal", "particle_line_reports"), ("reverse", "particle_product_dual"),
                            ("recover", "particle_product_same"), ("reverse", "particle_partner_double"),
                            ("line", "particle_product_reverse"), ("witness", "particle_product_tilt"),
                            ("return", "particle_grade_spectrum"), ("return", "particle_product_witness")):
            with self.subTest(start=start, lost=lost):
                n, target = check.NS + "particle_product_" + start, check.NS + lost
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
        for start, target in (("KeepsPartnerLine", "FrameZeros"), ("KeepsPartnerLine", "OperatorGain"),
                              ("particle_product_turn", "SectionOrder"), ("particle_product_make", "ResolvedLine"),
                              ("particle_product_zero", "FrameZeros"),
                              ("particle_product_tilt", "PairResolution"),
                              ("particle_product_axis", "FrameZeros"),
                              ("particle_product_reverse", "particle_product_make"),
                              ("particle_product_recover", "particle_product_thermal"),
                              ("particle_product_thermal", "particle_product_reverse"),
                              ("particle_product_class", "particle_product_witness")):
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
