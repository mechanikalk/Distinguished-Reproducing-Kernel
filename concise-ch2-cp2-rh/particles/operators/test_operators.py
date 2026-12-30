"""Exact external examples and negative tests of the operator audit."""
from fractions import Fraction as F
import gzip
import json
from math import comb
import unittest

import check_operators as check


def observe(weights, x, y):
    # Evaluate the weighted unitary-invariant column on a real slice.
    s = x*y
    return sum(comb(3, j)*s**j*weight for j, weight in enumerate(weights))


def diagonals(weights):
    return tuple(sum(comb(3, j)*u**j*w for j, w in enumerate(weights))/(1+F(u))**3
                 for u in range(4))


def invert(probes):
    # Interpolate the unnormalized cubic at the four measured shells.
    result = [F(0)]*4
    for i, value in enumerate(probes):
        poly = [value*(1+i)**3]
        for j in range(4):
            if i == j:
                continue
            poly = [(a-j*b)/(i-j) for a, b in zip([0]+poly, poly+[0], strict=True)]
        result = [a+b for a, b in zip(result, poly, strict=True)]
    return tuple(v/comb(3, j) for j, v in enumerate(result))


def response(label):
    # Solve the successive exchange equations from the unit value.
    w = [F(1)]
    back = 0
    for up, down in [(6, 3), (6, 4), (4, 3)]:
        delta = (label*w[-1]+back)/up
        w.append(w[-1]-delta)
        back = down*delta
    return tuple(w), label*w[-1]+back


class ObservationTests(unittest.TestCase):
    def test_off_diagonal(self):
        for weights in [(0, 0, 0, 0), (1, 1, 1, 1), (F(7, 3), -5, 0, 2)]:
            recovered = invert(diagonals(weights))
            self.assertEqual(weights, recovered)
            self.assertEqual(observe(recovered, F(-3, 4), 7), observe(weights, F(-3, 4), 7))
        self.assertEqual(observe((1, 1, 1, 1), -2, 7), (1-14)**3)

    def test_missing_probe(self):
        # With one probe dropped even a nonblank graph can look blank.
        for i in range(4):
            values = tuple(F(j == i) for j in range(4))
            weights = invert(values)
            self.assertEqual(diagonals(weights), values)
            self.assertNotEqual(observe(weights, 1, 4), 0)

    def test_profiles(self):
        sizes = range(1, 5)
        profiles = []
        for size in sizes:
            weights, residual = response(size**2-1)
            self.assertEqual(residual, 0)
            self.assertEqual(weights, invert(diagonals(weights)))
            profiles.append(weights)
        self.assertEqual(len(set(profiles)), 4)
        self.assertEqual(profiles[1], (1, F(1, 2), 0, F(-1, 2)))
        self.assertNotEqual(response(6)[1], 0)

    def test_factors(self):
        orders = set(range(4))
        variable = orders - {0}
        products = {a+b for a in variable for b in variable if a+b in orders}
        self.assertEqual(variable - products, {1})
        for x in [F(0), F(-4, 3), F(1), F(3, 2)]:
            b, c, d = 3*x, 3*x*x, x**3
            self.assertEqual((b/3)**2, c/3)
            self.assertEqual((b/3)*(c/3), d)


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
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "scalar action"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_circular_test(self):
        for name, target in [("SharedOperator", "WeightedSections"), ("OperatorRead", "RayLaw"),
                             ("WeightedSections", "SharedOperator"), ("OperatorMode", "SharedAtom"),
                             ("ProductMember", "PowerSpace"), ("SectionProduct", "ExchangeMode"),
                             ("particle_primitive", "SharedOperator"), ("particle_operator_class", "ZLabel"),
                             ("particle_operator_scalar", "ExchangeMode")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [*data[n][3], check.NS + target]
            with self.assertRaisesRegex(ValueError, "Assumed|presupposes|Circular|Prescribed"):
                check.selection(data)

    def test_thermal_support_path(self):
        n = check.NS + "particle_primitive"
        data = {**self.data, n: list(self.data[n])}
        data[n][3] = [*data[n][3], check.NS + "ReportSlots"]
        with self.assertRaisesRegex(ValueError, "Unexpected direct thermal support"):
            check.selection(data)

    def test_required_steps(self):
        for name, target in [("particle_operator_return", "particle_transfer_test"),
                             ("particle_unit_cyclic", "particle_generate"),
                             ("particle_fixed_chart", "particle_transverse"),
                             ("particle_operator_class", "particle_operator_agree"),
                             ("particle_operator_scalar", "particle_weighted_scalar"),
                             ("particle_operator_lift", "particle_operator_tomography"),
                             ("particle_operator_distinct", "particle_exchange_separate"),
                             ("particle_linear_indivisible", "particle_product_power"),
                             ("particle_primitive", "particle_column_products"),
                             ("particle_operator_primitive", "particle_sector_census"),
                             ("particle_operator_model", "particle_operator_return")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if not v.endswith("." + target)]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)


if __name__ == "__main__":
    unittest.main()
