"""Exact examples outside the Lean proof and negative controls for its audit."""
from fractions import Fraction as F
import gzip
import json
from math import comb
import unittest

import check_contrast as check


def shell(j):
    s = F(1) / (1+j)
    return j*s, s


def reading(weights, j):
    # Evaluate the normalized cubic directly, without the affine formula.
    x = F(j)
    return sum(comb(3, i)*w*x**i for i, w in enumerate(weights)) / (1+x)**3


def trace(weights):
    return sum((i+1)*w for i, w in enumerate(weights))


def change(weights, j, k):
    _, s = shell(j)
    return reading(weights, j)-1 + s*(reading(weights, k)-1)


class ContrastTests(unittest.TestCase):
    def test_join_and_order(self):
        shells = (0, 1, 2, 3, F(2, 7), F(13, 4))
        for j in shells:
            q, s = shell(j)
            for k in shells:
                p, t = shell(k)
                joined = (1+j)*(1+k)-1
                self.assertEqual(shell(joined), (q+s*p, s*t))
                self.assertEqual(q+s*p, p+t*q)
                # Order and both join equations hold even for the identity
                # and other operators with nonzero projection trace.
                for d in (0, 1, -1, F(1, 7), F(-1, 2)):
                    weights = tuple(1+i*d for i in range(4))
                    self.assertEqual(reading(weights, j)-1, 3*d*q)
                    self.assertEqual(change(weights, j, k), change(weights, k, j))
                    self.assertEqual(change(weights, j, k), reading(weights, joined)-1)
                    self.assertEqual(trace(weights) == 0, d == F(-1, 2))

    def test_balance_and_anchors(self):
        for d in (0, 1, -1, F(1, 7), F(-1, 2)):
            weights = tuple(1+i*d for i in range(4))
            self.assertEqual(trace(weights), 10*weights[2])
            balanced = trace(weights) == 0
            self.assertEqual(reading(weights, 1) == F(1, 4), balanced)
            self.assertEqual(reading(weights, 2) == 0, balanced)
            self.assertEqual(reading(weights, 0), 1)
            for j in (1, 2, 3, 4, F(3, 2), F(1, 10)):
                q, s = shell(j)
                z = reading(weights, j)
                self.assertEqual(z + q/2 == s, balanced)
                if balanced:
                    self.assertEqual(z == 0, j == 2)
                    self.assertEqual(z == F(1, 4), s+s == 1)

    def test_trace_without_order(self):
        # Even the critical value and the trace together miss this case.
        weights = (1, -4, 5, -2)
        self.assertEqual(trace(weights), 0)
        self.assertEqual(reading(weights, 1), F(1, 4))
        self.assertEqual(reading(weights, 2), F(7, 9))
        self.assertNotEqual(change(weights, 1, 2), change(weights, 2, 1))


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
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "order agreement"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_missing_cross_comparison(self):
        n = check.NS + "particle_order_affine"
        target = check.NS + "particle_order_cross"
        self.assertIn(target, self.data[n][3])
        data = {**self.data, n: list(self.data[n])}
        data[n][3] = [v for v in data[n][3] if v != target]
        with self.assertRaisesRegex(ValueError, "Missing dependency"):
            check.selection(data)

    def test_product_rule_in_selection(self):
        result = check.NS + "particle_contrast_selection"
        product = check.NS + "ProductRule"
        reached = check.lock.closure(self.data, result)
        self.assertNotIn(product, reached)
        for n in (result, check.NS + "particle_operator_rows"):
            with self.subTest(dependency=n):
                self.assertIn(n, reached)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [*data[n][3], product]
                self.assertIn(product, check.lock.closure(data, result))
                with self.assertRaises(ValueError):
                    check.selection(data)


if __name__ == "__main__":
    unittest.main()
