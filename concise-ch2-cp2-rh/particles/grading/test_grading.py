"""Exact arithmetic examples outside the proof, and negative controls."""
from fractions import Fraction as F
import gzip
import json
from math import comb
import unittest

import check_grading as check


def response(label):
    # Solve the successive exchange equations from the unit value.
    w = [F(1)]
    back = 0
    for up, down in [(6, 3), (6, 4), (4, 3)]:
        delta = (label*w[-1]+back)/up
        w.append(w[-1]-delta)
        back = down*delta
    return tuple(w), label*w[-1]+back


def product_rule(weights):
    return all(weights[i+j] + 1 == weights[i] + weights[j]
               for i in range(4) for j in range(4-i))


def multiply(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def column(weights, x, y):
    # Gaussian pairs, with exact integer and rational operations throughout.
    (a, b), (c, d) = [multiply(u, (v[0], -v[1])) for u, v in zip(x, y, strict=True)]
    z = (a+c, b+d)
    u, v = 1, 0
    real = imag = 0
    for j, weight in enumerate(weights):
        real += weight*comb(3, j)*u
        imag += weight*comb(3, j)*v
        u, v = multiply((u, v), z)
    return real, imag


class GradingTests(unittest.TestCase):
    def test_product_only(self):
        for d in (0, 1, -1, F(1, 7), F(-1, 2)):
            weights = [1+j*d for j in range(4)]
            self.assertTrue(product_rule(weights))
            self.assertFalse(product_rule([w*2 for w in weights]))
            for j in range(4):
                alternate = weights.copy()
                alternate[j] += 1
                self.assertFalse(product_rule(alternate))

    def test_exchange_and_product(self):
        selected = []
        for j in range(4):
            label = (j+1)**2-1
            weights, defect = response(label)
            self.assertEqual(defect, 0)
            if product_rule(weights):
                selected.append((label, weights))
            self.assertFalse(product_rule([F(1, 3)*x for x in weights]))
        self.assertEqual(selected, [(0, (1, 1, 1, 1)), (3, (1, F(1, 2), 0, F(-1, 2)))])
        self.assertNotEqual(response(6)[1], 0)

    def test_quarter_turn(self):
        weights, _ = response(3)
        for turn in ((0, 1), (0, -1)):
            phases = [(1, 0)]
            for _ in range(3):
                phases.append(multiply(turn, phases[-1]))
            self.assertEqual(len(set(phases)), 4)
            for j, (u, b) in enumerate(zip(phases, weights, strict=True)):
                self.assertEqual(2*b+j, 2)
                self.assertEqual(u[1] == 0, j in (0, 2))
                self.assertEqual(u[0] == 0, j in (1, 3))
            self.assertEqual(multiply(turn, phases[3]), phases[0])  # Why truncation matters.

    def test_columns(self):
        weights, _ = response(3)
        points = [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((1, 2), (2, -1)), ((-1, 0), (2, 1))]
        for x in points:
            for y in points:
                u, v = column(weights, x, y)
                self.assertEqual(column(weights, y, x), (u, -v))
        self.assertNotEqual(column(weights, points[1], points[2])[1], 0)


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
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "product rule"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_circular_test(self):
        for name, target in [("ProductRule", "ExchangeMode"), ("ChangesSection", "OperatorGain"),
                             ("OperatorGain", "PowerSpace"), ("ExchangeReading", "OperatorMode"),
                             ("ExchangeReading", "ProductRule"), ("particle_phase_grade", "OperatorGain"),
                             ("particle_product_iff", "ExchangeReading"),
                             ("particle_affine_mode", "particle_exchange_spectrum")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [*data[n][3], check.NS + target]
            with self.assertRaisesRegex(ValueError, "Assumed|Circular"):
                check.selection(data)

    def test_required_steps(self):
        for name, target in [("particle_grading_return", "particle_transfer_test"),
                             ("particle_product_iff", "particle_product_unit"),
                             ("particle_product_iff", "particle_product_grade"),
                             ("particle_product_grade", "particle_product_power"),
                             ("particle_grade_normal", "particle_operator_tomography"),
                             ("particle_grade_selection", "particle_affine_mode"),
                             ("particle_grade_branches", "particle_operator_distinct"),
                             ("particle_multiplier_grade", "particle_sector_inclusion"),
                             ("particle_grade_spectrum", "particle_space_live"),
                             ("particle_grade_columns", "aq_star"),
                             ("particle_grade_phase", "particle_phase_grade"),
                             ("particle_grade_parity", "particle_phase_values"),
                             ("particle_grading_model", "particle_grading_return")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if not v.endswith("." + target)]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)


if __name__ == "__main__":
    unittest.main()
