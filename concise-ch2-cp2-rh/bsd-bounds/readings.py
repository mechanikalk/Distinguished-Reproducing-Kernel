"""Finite integer checks of the estimates. None tests an eventual assertion."""
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path
import unittest

prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-omission" / "readings.py"))
curve, total, divisors = (prior[key] for key in ("curve", "total", "divisors"))
LIMIT = curve["LIMIT"]


def column(p, a, depth, length=14):
    """Test the whole trace box, including extremes, without assuming a curve."""
    row = [1, a]
    for _ in range(2, length):
        row.append(a*row[-1] - p*row[-2])
    for _ in range(depth):
        row = list(accumulate(row))
    return row


def brackets(n, m, k, p):
    c = 4*m*k
    if c > n or p < 2:
        raise ValueError("No scale at this input")
    d = 1
    while c*(p*d)**2 <= n:
        d *= p
    a = n - n % d
    return d, a, a+d


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.layers = {}
        for ab in prior["MODELS"]:
            row = list(curve["coefficients"](*ab))
            for i in range(5):
                cls.layers[ab, i] = row
                row = divisors(row)

    def test_base(self):
        for (ab, i), row in self.layers.items():
            if i == 0:
                self.assertTrue(all(abs(x) <= n for n, x in enumerate(row)), ab)
                for p in curve["PRIMES"]:
                    if curve["omitted"](*ab) % p == 0:
                        self.assertFalse(any(row[p::p]))

    def test_two_steps(self):
        for p in curve["PRIMES"][:20]:
            for a in range(-p, p+1):
                row = column(p, a, 0)
                self.assertLessEqual(abs(a*a - p), p*p - p)
                for j in range(2, len(row)):
                    prev = p*row[j-3] if j > 2 else 0
                    self.assertEqual(row[j] + a*prev, (a*a - p)*row[j-2])
                    self.assertLessEqual(abs(row[j]), p**j)

    def test_prime_power_cost(self):
        for p in curve["PRIMES"][:13]:
            for a in range(-p, p+1):
                for depth in range(6):
                    for j, x in enumerate(column(p, a, depth)):
                        self.assertLessEqual(abs(x), (2**depth)*p**j)

    def test_extremes_and_middle(self):
        cases = set()
        for p in curve["PRIMES"][:20]:
            for i in range(6):
                if p < 2*((i+1)+(i+2)):
                    continue
                for a in range(-p, p-i):
                    extreme = abs(a) > p-i-1
                    cases.add((i, extreme))
                    for j in range(i+1):
                        row = column(p, a, j)
                        for z, (x, y) in enumerate(zip(row, row[1:])):
                            self.assertLessEqual(abs(y), p**(z+1))
                            if extreme:
                                self.assertLessEqual(x*y, 0)
                                self.assertGreaterEqual(abs(y), (i+2-j)*abs(x))
        self.assertEqual(len(cases), 12)
        self.assertGreater(column(23, 23, 1)[1], 23)

    def test_direction(self):
        # The finite k is calculated only over the range we actually read.
        seen = set()
        for row in self.layers.values():
            k = max((abs(x)+n-1)//n for n, x in enumerate(row) if n)
            slopes, sums = list(accumulate(row)), total(row)
            for n in range(25, LIMIT-20, 3):
                for m in (1, 3, 7):
                    for sign in (1, -1):
                        direction = 1 if sign*slopes[n] >= 0 else -1
                        x = sign*m*sums[n]
                        for d in range(isqrt(n//(4*m*k))+1):
                            b = n + direction*d
                            self.assertLessEqual(x, sign*m*sums[b] + 2*m*k*n*d*d)
                            if x > n*n:
                                self.assertGreater(8*sign*m*sums[b], b*b)
                                if d:
                                    seen.add((direction, sign))
        self.assertEqual(len(seen), 4)

    def test_mesh(self):
        for p in (2, 3, 6, 10, 30):
            for m, k in ((1, 1), (3, 1), (5, 17)):
                for n in (4*m*k, 4*m*k*p*p-1, 4*m*k*p*p, 10**9+103, 10**35):
                    d, a, b = brackets(n, m, k, p)
                    self.assertLessEqual(a, n)
                    self.assertLess(n, b)
                    self.assertLessEqual(4*m*k*d*d, n)
                    self.assertLess(n, 4*m*k*(p*d)**2)
                    for endpoint in (a, b):
                        self.assertEqual(endpoint % d, 0)
                        self.assertLessEqual(d*d, endpoint)
                        self.assertLessEqual(endpoint, 8*m*k*p*p*d*d)
                        self.assertLessEqual(n, 2*endpoint)

    def test_recovery(self):
        cases = set()
        for row in self.layers.values():
            k = max((abs(x)+n-1)//n for n, x in enumerate(row) if n)
            sums = total(row)
            for p in (2, 3, 6):
                for m in (1, 2, 10):
                    for n in range(4*m*k, LIMIT-20, 3):
                        d, a, b = brackets(n, m, k, p)
                        endpoints = all(8*m*abs(sums[i]) <= i*i for i in (a, b))
                        if endpoints:
                            self.assertLessEqual(m*abs(sums[n]), n*n)
                        if a < n < b:
                            cases.add((p, endpoints, m*abs(sums[n]) <= n*n))
        self.assertEqual(len(cases), 9)


if __name__ == "__main__":
    unittest.main()
