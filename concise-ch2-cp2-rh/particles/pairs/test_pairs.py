"""Exact partner calculations and mutations of the recorded proof graph."""
from fractions import Fraction as F
import gzip
from itertools import combinations
import json
import unittest

import check_pairs as check
from test_partners import Scalar, I, partner, evaluate, rotate
from test_products import product, proportional


class PairTests(unittest.TestCase):
    phases = (Scalar(1), -I, I, Scalar(F(3, 5), F(4, 5)))
    zero, unit = Scalar(0), Scalar(1)

    def test_exchange_in_both_directions(self):
        for j in range(4):
            h = tuple(Scalar(k+1, 2*k-1) for k in range(j+1))
            for u in self.phases:
                s = partner(h, u)
                for v in self.phases:
                    a = (u*v.conjugate())**j
                    self.assertEqual(a*a.conjugate(), 1)
                    self.assertEqual(partner(h, v), tuple(a*z for z in s))
                    self.assertEqual(partner(s, v), tuple((-1)**j*a*z for z in h))
                    for x in ((1, 0), (0, 1), (1+I, 2-I)):
                        self.assertEqual(evaluate(s, rotate(x, u)), evaluate(h, x).conjugate())

    def test_mixed_orders_give_at_least_three_outputs(self):
        # The three phases separate all differences in orders 1, 2, 3.
        for j, k in combinations(range(4), 2):
            p = tuple(Scalar(l+1) for l in range(j+1))
            q = tuple(Scalar(l, 1) for l in range(k+1))
            readings = [partner(p, v)+partner(q, v) for v in
                        (self.unit, I, self.phases[-1])]
            for a, b in combinations(readings, 2):
                self.assertFalse(proportional(a, b))

    def test_one_reversal_fixes_mixed_example(self):
        q = (self.zero, I, self.zero)
        h = (self.unit,) + q
        self.assertEqual(h, (self.unit,) + partner(q, self.unit))
        self.assertFalse(proportional(h, (self.unit,) + partner(q, I)))

    def test_distinct_partner_in_each_positive_order(self):
        for j in range(4):
            h = (self.unit,) + (self.zero,)*j
            for phase in self.phases:
                self.assertEqual(proportional(h, partner(h, phase)), j == 0)

    def test_oblique_and_perpendicular_quadratics(self):
        e, f = (self.unit, self.zero), (self.zero, self.unit)
        d = Scalar(F(1, 2), F(-1, 2))
        for v, keep in ((f, True), ((d, d), False)):
            h = product(e, v)
            s = partner(h, self.unit)
            for phase in self.phases:
                t = partner(h, phase)
                self.assertTrue(proportional(s, t))
                self.assertEqual(proportional(h, t), keep)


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
        for start, lost in (("three", "particle_reverse_phase"), ("three", "particle_pair_step"),
                            ("three", "particle_pair_coincide"), ("three", "particle_pair_chain"),
                            ("three", "particle_pair_twice"), ("order", "particle_phase_grade"),
                            ("exact", "particle_pair_global"), ("witness", "particle_pair_oblique"),
                            ("atom", "particle_sector_census"), ("compare", "particle_partner_double"),
                            ("exchange", "particle_pair_compare"), ("exchange", "particle_pair_keep"),
                            ("return", "particle_grade_spectrum"), ("return", "particle_pair_exchange"),
                            ("return", "particle_pair_atom"), ("outside", "particle_product_single")):
            with self.subTest(start=start, lost=lost):
                n, target = check.NS + "particle_pair_" + start, check.NS + lost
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
        for start, target in (("OnePartnerLine", "KeepsPartnerLine"), ("OnePartnerLine", "OperatorGain"),
                              ("TwoPartnerLines", "SectionOrder"), ("TwoPartnerLines", "SharedAtom"),
                              ("particle_pair_three", "particle_partner_global"),
                              ("particle_pair_compare", "OnePartnerLine"),
                              ("particle_pair_atom", "particle_pair_gain"),
                              ("particle_pair_global", "TwoPartnerLines")):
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
