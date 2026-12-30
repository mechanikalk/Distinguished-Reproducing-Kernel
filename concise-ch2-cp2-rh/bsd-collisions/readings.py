"""Small integer checks of both partitions. No part of the Lean proof reads this file."""

from collections import Counter
from itertools import accumulate
from pathlib import Path
from runpy import run_path
import unittest

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
general = rows["general"]
CURVES = ((0, 8), (-7, 10), (-1, 0), (-1, 1))


def compare(a, b, p):
    values = [(x**3 + a*x + b) % p for x in range(p)]
    s = Counter(values)
    r = Counter(y*y % p for y in range(p))
    pairs = Counter(values[x] for x in range(p) for z in range(p)
                    if (x*x + x*z + z*z + a) % p == 0)
    counts = [(s[t], r[t], r[(2*b - t) % p], pairs[t]) for t in range(p)]
    c = sum(m*u for m, u, _, _ in counts)
    d = sum(pairs.values())
    j = sum(u*v for _, u, v, _ in counts)
    return counts, c, d, j


def sums(a, b, depth=4):
    f = general["coefficients"](a, b)
    for _ in range(depth):
        first = tuple(accumulate(f))
        yield first[-1], sum(first)
        f = rows["full"](f)


class Checks(unittest.TestCase):
    def test_fibres(self):
        for p in general["PRIMES"]:
            if p > 43:
                break
            for a in range(-4, 5):
                for b in range(-4, 5):
                    counts, c, d, j = compare(a, b, p)
                    self.assertEqual(c+1, general["count"](a, b, p))
                    self.assertEqual(c, sum(m*v for m, _, v, _ in counts))
                    self.assertEqual(j, sum((y*y + z*z - 2*b) % p == 0
                                            for y in range(p) for z in range(p)))
                    for m, u, v, charge in counts:
                        self.assertLessEqual(max(u, v), 2)
                        self.assertLessEqual(m, 3)
                        self.assertLessEqual(3*m, charge + 3)
                        for q in (u, 2-u):
                            self.assertLessEqual(3*m*q, 3*q + 2*charge)
                        for k in (m, 3-m):
                            self.assertLessEqual(2*k*(u+v), 4*k + 3*u*v)
                    self.assertLessEqual(3*abs(p-c), 2*d)
                    self.assertLessEqual(4*abs(p-c), 3*j)
                    if (3*a) % p:
                        self.assertLessEqual(d, p+2)
                    if (2*b) % p:
                        self.assertLessEqual(j, p+2)

    def test_exceptional_factors(self):
        self.assertEqual(compare(0, 8, 7)[1:], (11, 13, 8))
        self.assertEqual(compare(-1, 0, 13)[1:], (7, 12, 25))

    def test_full_prime_powers(self):
        for a, b in CURVES:
            f = general["coefficients"](a, b)
            for p in general["PRIMES"]:
                if general["omitted"](a, b) % p == 0:
                    continue
                self.assertEqual(f[p], 1+p-general["count"](a, b, p))
                for n in range(p, len(f), p):
                    if (3*a) % p and p >= 14:
                        self.assertLessEqual(6*abs(f[n]), 5*n)
                    if (2*b) % p and p >= 20:
                        self.assertLessEqual(8*abs(f[n]), 7*n)

    def test_first_and_second(self):
        self.assertEqual(list(sums(0, 8)), [
            (-199, -7336), (-234, -13222), (1683, 957542), (13094, 6194346)])
        self.assertEqual(list(sums(-1, 0)), [
            (9, 2432), (912, 441832), (6447, 2939628), (26830, 11685510)])


if __name__ == "__main__":
    unittest.main()
