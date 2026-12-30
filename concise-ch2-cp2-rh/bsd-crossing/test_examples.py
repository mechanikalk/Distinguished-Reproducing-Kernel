"""Finite regression checks only. These samples imply no eventual bound."""

from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest

scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
layers, totals, limit = (scans[k] for k in ("layers", "totals", "LIMIT"))


def slice_totals(row, d, t):
    """Scan the selected original entries directly, without interpolation."""
    return totals(v if n % d == 0 and gcd(n // d, t) == 1 else 0
                  for n, v in enumerate(row))


class Crossing(unittest.TestCase):
    def test_first_sum(self):
        for curve in scans["CURVES"]:
            rows = layers(*curve)
            for i in range(4):
                raw = tuple(accumulate(rows[i]))
                passed = tuple(accumulate(rows[i + 1]))
                for n in (*range(201), 997, limit):
                    tail = sum(raw[n // d] for d in range(2, n + 1))
                    self.assertEqual(raw[n] + tail, passed[n])

    def test_odd_gap(self):
        for n in (*range(1, 201), 997, limit):
            gap = 2*n*n
            for i in range(2, n + 1):
                a, b = 2*i-1, 2*i+1
                cost = 3*(n // i)**2
                self.assertLessEqual(a*b*cost, 12*n*n)
                gap -= cost
                self.assertGreaterEqual(b*gap, 6*n*n)
        # Half the square would already fail at 12.
        tail = sum((12 // i)**2 for i in range(2, 13))
        self.assertEqual(tail, 75)
        self.assertGreater(2*tail, 12**2)

    def test_block(self):
        m, length = 5, 3
        k = (length + 1)*m
        for A, B, depth, n in [(0, 8, 0, 132), (-3, 1, 1, 95), (-7, 10, 2, 65)]:
            row = layers(A, B)[depth]
            first, double = tuple(accumulate(row)), totals(row)
            self.assertLessEqual(k*abs(double[n]), n*n)
            for x in range(n, n + length + 1):
                if x > n:
                    self.assertLessEqual(k*abs(first[x]), x*x)
                self.assertLessEqual(m*abs(double[x]), x*x)

    def test_common_interval(self):
        t, n, b = 35, 16, 20
        # All patterns supported on 5 and 7 with d*b inside the scan.
        patterns = [d for d in range(1, limit // b + 1)
                    if all(d % p or t % p == 0 for p in scans["PRIMES"])]
        self.assertEqual(patterns, [1, 5, 7, 25, 35, 49])
        for A, B, depth, m in [(0, 8, 0, 19), (-3, 1, 1, 3), (-1, -1, 2, 1)]:
            row = layers(A, B)[depth]
            rough = slice_totals(row, 1, t)
            self.assertEqual({(row[d] > 0) - (row[d] < 0) for d in patterns}, {-1, 0, 1})
            for r in range(n-2, b+1):
                self.assertLessEqual(m*abs(rough[r]), r*r)
            for d in patterns:
                self.assertLessEqual(abs(row[d]), d)
                actual = slice_totals(row, d, t)
                for N in range(d*n, d*b + 1):
                    q, h = divmod(N, d)
                    value = row[d]*((d-1-h)*rough[q-1] + (h+1)*rough[q])
                    self.assertEqual(actual[N], value)
                    self.assertLessEqual(m*abs(actual[N]), N*N)

    def test_signed_example_and_support(self):
        row = layers(0, 8)[0]
        self.assertEqual(slice_totals(row, 1, 35)[14:21], (10, 9, 8, 7, 6, -3, -12))
        self.assertEqual(slice_totals(row, 25, 35)[437], -935)
        # If 5 is absent from the mask, a second factor 5 can enter the quotient.
        self.assertEqual(row[5], 0)
        self.assertEqual(slice_totals(row, 5, 7)[25], -5)


if __name__ == "__main__":
    unittest.main()
