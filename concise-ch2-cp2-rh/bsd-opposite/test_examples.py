"""Exact finite checks on the original signed scans, separate from the Lean proof."""

from functools import lru_cache
from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest


scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
layers, totals = scans["layers"], scans["totals"]


@lru_cache(None)
def units(t):
    return sum(gcd(t, j) == 1 for j in range(1, t + 1))


class Opposite(unittest.TestCase):
    def test_repeated_and_fresh(self):
        for t in range(1, 81):
            for p in (2, 3, 5, 7, 11, 13):
                copies = p if t % p == 0 else p - 1
                self.assertEqual(units(p*t), copies * units(t))

    def test_square_is_needed(self):
        row = layers(-1, 1)[2]
        self.assertEqual((row[5], row[25], row[7]), (0, -2, -2))
        self.assertEqual(row[35], 0)
        d = 25 * 7
        self.assertEqual(row[d], 4)
        for t in (35, 175, 245, 1225):
            self.assertLessEqual(t * abs(row[d]), d * units(t))
        for q in range(1, len(row) // d + 1):
            if gcd(q, d) == 1:
                self.assertEqual(row[d*q], row[d] * row[q])
        self.assertNotEqual(row[d*5], row[d] * row[5])

    def test_refining_the_same_class(self):
        # For each new offset choose one spacing coprime to the
        # previous period. Check all earlier requirements again.
        a, u = 1, 3
        conditions = []
        for offset, d in ((0, 5), (1, 7), (2, 11), (0, 13), (1, 17), (2, 19)):
            self.assertEqual(gcd(d, u), 1)
            a = next(a + t*u for t in range(d*d) if (a + t*u + offset) % (d*d) == d)
            u *= d*d
            conditions.append((offset, d))
            for z in (a, a + u, a + 3*u):
                self.assertEqual(z % 3, 1)
                for j, spacing in conditions:
                    q, rem = divmod(z + j, spacing)
                    self.assertEqual((rem, q % spacing), (0, 1))

    def test_same_interval_different_starting_totals(self):
        z, n, m = 59, 2, 2
        first, second = layers(-1, 1)[1:3]
        self.assertEqual(first[z:z+3], (1, -1, -1))
        self.assertEqual(second[z:z+3], (2, 0, 0))
        self.assertEqual(totals(first)[z:z+3], (-116, -126, -137))
        self.assertEqual(totals(second)[z:z+3], (2885, 2968, 3051))
        for row in (first, second):
            t = totals(row)
            slope = sum(row[:z+1])
            for j in range(n+1):
                self.assertLessEqual(m*n*n*abs(row[z+j]), z+j)
                self.assertLessEqual(m*abs(t[z+j] - t[z] - j*slope), z+j)
        self.assertLessEqual(m*abs(totals(first)[z]), z*z)
        self.assertGreater(m*abs(totals(second)[z]), z*z)

    def test_interpolation(self):
        # Use a finite bound on each checked row only.
        checks = 0
        for curve in scans["CURVES"]:
            for row in layers(*curve)[:4]:
                t, slope = totals(row), tuple(accumulate(row))
                k = max((abs(x)+i-1)//i for i, x in enumerate(row) if i)
                for u in (1, 2, 5, 8):
                    for z in range(u, len(row)-u):
                        i = z + u
                        cost = k*i*u*u
                        for j in range(u+1):
                            self.assertLessEqual(abs(t[z+j] - t[z] - j*slope[z]), cost)
                        for m in (1, 2, 3):
                            if 20*m*k*u*u > z or 20*m*abs(t[z]) > z*z or 20*m*abs(t[i]) > i*i:
                                continue
                            checks += 1
                            for x in range(z, i+1):
                                self.assertLessEqual(m*abs(t[x]), x*x)
        self.assertGreater(checks, 1000)


if __name__ == "__main__":
    unittest.main()
