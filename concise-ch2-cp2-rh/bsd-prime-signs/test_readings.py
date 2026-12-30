"""Finite examples from the existing rows. Lean imports no numerical data."""
from fractions import Fraction
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest


rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))


class PrimeSigns(unittest.TestCase):
    def test_one_equation(self):
        f = rows["layers"](-1, 1)[0]
        self.assertEqual(f[1:8], (1, 0, 0, 0, -2, 0, -4))
        self.assertEqual(sum(Fraction(f[i], i) for i in range(1, 8)), Fraction(1, 35))
        self.assertEqual((f[11], f[121], f[131]), (2, -7, -15))
        self.assertEqual(f[55], f[5] * f[11])

    def test_each_cut_prefix(self):
        powers = set()
        for p in rows["PRIMES"]:
            d = p
            while d <= rows["LIMIT"]:
                powers.add(d)
                d *= p
        for A, B in rows["CURVES"]:
            for depth, row in enumerate(rows["layers"](A, B)[:3]):
                for cut in (1, 5, 5 * 7 * 11):
                    signed = positive = negative_powers = 0
                    for d, x in enumerate(row[1:], 1):
                        if gcd(d, cut) != 1:
                            continue
                        signed += Fraction(x, d)
                        positive += Fraction(max(x, 0), d)
                        if d in powers:
                            negative_powers += Fraction(max(-x, 0), d)
                        point = (A, B, depth, cut, d)
                        self.assertGreaterEqual(positive, 1, point)
                        self.assertLessEqual(positive - signed, positive * negative_powers, point)
                        if 2 * signed < 1:
                            self.assertGreaterEqual(2 * negative_powers, 1, point)


if __name__ == "__main__":
    unittest.main()
