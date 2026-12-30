"""Finite checks of the interval calculations. They do not decide a limiting rate."""
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path
import unittest


class Examples(unittest.TestCase):
    def test_block_clearing(self):
        h = [Fraction()]
        for i in range(1, 31*32+1):
            h.append(h[-1]+Fraction(1, i))
        for c in range(1, 32):
            for j in range(1, c+1):
                self.assertLessEqual(h[j]-h[j-1], 2*(h[(j+1)*c]-h[j*c]))
            end = c*(c+1)
            self.assertLessEqual(h[c], 2*(h[end]-h[c]))
            self.assertLess(2*h[end], 8*(h[end]-h[c]))

    def test_both_orders(self):
        # The one-sided comparisons can first succeed in either order.
        # Walk through all short signed first sums satisfying the step bound.
        orders = set()
        for steps in product(range(-4, 5), repeat=4):
            for start in (-8, 8):
                x = start
                values = {}
                for n, step in enumerate(steps, 2):
                    x += step
                    values[n] = x
                pos = [n for n, y in values.items() if y+n*n >= 0]
                neg = [n for n, y in values.items() if -y+n*n >= 0]
                if pos and neg:
                    lo, hi = sorted((pos[0], neg[0]))
                    orders.add((pos[0] > neg[0])-(pos[0] < neg[0]))
                    self.assertTrue(any(abs(values[n]) <= n*n for n in range(lo, hi+1)))
        self.assertEqual(orders, {-1, 0, 1})
        # Without the step bound the two signs can skip the entire box.
        self.assertFalse(any(abs(y) <= n*n for n, y in ((2, 5), (3, -10))))

    def test_run_and_later_failure(self):
        data = run_path(str(Path(__file__).resolve().parents[1] / "bsd-chord-return/readings.py"))
        row, full, *_ = data["curve"]["layers"](5, 0)
        proper = [0]*len(row)
        for i in range(1, len(row)):
            for j in range(i+i, len(row), i):
                proper[j] += row[i]
        first, increment, successor = map(data["affine"]["total"], (row, proper, full))
        for t in range(1, len(row)):
            self.assertEqual(first[t]+increment[t], successor[t])
        def good(t):
            return 10*max(abs(first[t]), abs(increment[t]), abs(successor[t])) <= t*t
        n = 463
        r = isqrt(n)
        self.assertFalse(good(n-1))
        self.assertTrue(all(good(t) for t in range(n, n+2*r+1)))
        self.assertEqual(next(t for t in range(n, len(row)) if not good(t)), 570)
        self.assertEqual((first[570], increment[570], successor[570]), (5466, 27085, 32551))
        for d in range(1, r+1):
            a = (n//d+1)*d
            self.assertTrue(n < a <= n+d and a+d <= n+2*r)
            for i in range(d+1):
                self.assertEqual((a+i) % d, i % d)
                self.assertTrue(good(a+i))


if __name__ == "__main__":
    unittest.main()
