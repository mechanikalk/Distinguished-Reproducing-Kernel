"""Exact checks of the quadratic return and the saved dependency graph."""
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_thirds as check


class ShareTests(unittest.TestCase):
    def test_one_unit_and_cancellation(self):
        high, low = Fraction(2, 3), Fraction(-1, 3)
        self.assertEqual(high - low, 1)
        self.assertEqual(high + low + low, 0)
        # Either equation alone leaves alternatives.
        self.assertEqual((high+1) - (low+1), 1)
        self.assertNotEqual((high+1) + 2*(low+1), 0)
        self.assertEqual(2*high + 4*low, 0)
        self.assertNotEqual(2*high - 2*low, 1)

    def test_scales(self):
        for divisor in (Fraction(-3), Fraction(1, 3), 1, 2, 3, 4, 6, 9):
            high, low = Fraction(2)/divisor, Fraction(-1)/divisor
            self.assertEqual(high + 2*low, 0)
            self.assertEqual(high - low == 1, divisor == 3)

    def test_both_cases(self):
        # Each scalar phase has square whose sum with its conjugate is -1.
        # Opposite phases multiply to one. Work on all three products.
        for a, b in product((-1, 1), repeat=2):
            gains = [-1, 2 if a != b else -1, -1]
            share = [Fraction(g, 3) for g in gains]
            self.assertEqual(set(share), {Fraction(-1, 3)} | ({Fraction(2, 3)} if a != b else set()))
            self.assertEqual(sum(share), 0 if a != b else -1)
            self.assertEqual([Fraction(1, 3)+q for q in share], [0, int(a != b), 0])

    def test_exchange_label(self):
        # The independently measured second coordinate is 1 - j(j+2)/6.
        second = {j: 1 - Fraction(j*(j+2), 6) for j in range(4)}
        self.assertEqual([j for j in second if second[j] == Fraction(-1, 3)], [2])
        self.assertEqual(1 + second[2], Fraction(2, 3))

    def test_mixture(self):
        # One gain would act the same on both terms of A²+AB.
        x, y = Fraction(-1, 3), Fraction(2, 3)
        self.assertNotEqual(x, y)
        for u, v in product(range(-3, 4), repeat=2):
            self.assertEqual(Fraction(u+v, 3)+x*u+y*v, v)
            self.assertEqual(x*u+y*v == x*(u+v), v == 0)
            self.assertEqual(x*u+y*v == y*(u+v), u == 0)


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
        for start, lost in (("return", "particle_factor_gap"), ("return", "particle_third_scale"),
                            ("exchange", "particle_mode_chain"), ("exchange", "particle_exchange_normal"),
                            ("return", "particle_third_exchange"), ("return", "particle_third_balance"), ("census", "thermal_census_shape"),
                            ("frame", "particle_trace_lines"), ("frame", "particle_factor_complete"),
                            ("all", "particle_joint_cases"), ("all", "particle_third_average"),
                            ("classify", "particle_joint_power"), ("classify", "particle_joint_peak"),
                            ("average", "particle_third_census"), ("model", "particle_third_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_third_" + start
                target = check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("CensusGain", "particle_third_balance"), ("CensusGain", "PairResolution"),
                              ("CensusGain", "particle_third_frame"), ("particle_third_balance", "CensusGain"),
                              ("particle_third_exchange", "TraceGain"), ("particle_third_exchange", "CensusGain"),
                              ("particle_third_scale", "ProjectionCensus"), ("particle_third_frame", "CensusGain"),
                              ("particle_third_classify", "particle_third_frame"),
                              ("particle_third_average", "particle_third_classify")):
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
