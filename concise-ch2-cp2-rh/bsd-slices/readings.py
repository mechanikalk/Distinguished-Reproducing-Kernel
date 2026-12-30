"""Finite integer checks for exact prime-power slices. No limit tests."""
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-omission" / "readings.py"))
curve, omit, total, divisors, stride, spaced = (
    base[key] for key in ("curve", "omit", "total", "divisors", "stride", "spaced"))
LIMIT = curve["LIMIT"]


def select(row, d, t):
    """Use the original entries directly, independently of factorization."""
    return [value if n % d == 0 and gcd(n // d, t) == 1 else 0
            for n, value in enumerate(row)]


def support(row):
    return {n for n, value in enumerate(row) if value}


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.layers = {}
        for ab in base["MODELS"]:
            row = list(curve["coefficients"](*ab))
            for i in range(5):
                cls.layers[ab, i] = row
                row = divisors(row)

    def test_first_power(self):
        branches = set()
        for (ab, i), row in self.layers.items():
            h = curve["omitted"](*ab)
            for p in curve["PRIMES"]:
                if p*p > LIMIT:
                    break
                if h % p == 0 or p <= i*i:
                    continue
                count = curve["count"](*ab, p) - 1 - i
                self.assertEqual(count + row[p], p)
                branches.add((i, count == p))
                if count == p:
                    self.assertLessEqual(row[p*p], i*i - p)
                    self.assertLess(row[p*p], 0)
                    self.assertFalse(support(select(row, p, p)))
                else:
                    self.assertNotEqual(row[p], 0)
        for i in range(3):
            for square in (False, True):
                self.assertIn((i, square), branches)

    def test_slice_values(self):
        for row in self.layers.values():
            for d in (1, 2, 4, 5, 6, 7, 25, 35, 49, 75, 121, 175):
                for t in (d, d*6, d*5**3*11):
                    cofactor = omit(row, t)
                    direct = select(row, d, t)
                    self.assertEqual(direct, [row[d]*v for v in stride(cofactor, d)])
                    self.assertEqual(direct[d], row[d])

    def test_endpoint_and_pass(self):
        for row in self.layers.values():
            for d, t in ((1, 1), (2, 6), (5, 5), (7, 35), (25, 175), (35, 70), (175, 175)):
                f, g = omit(row, t), select(row, d, t)
                for _ in range(3):
                    self.assertEqual(g, [row[d]*v for v in stride(f, d)])
                    m, s = total(f), total(g)
                    for n in range(len(f)//d):
                        end = d*(n+1)-1
                        self.assertEqual(s[end], row[d]*d*m[n])
                        if n:
                            self.assertTrue(n <= end <= 2*d*n)
                    f, g = divisors(f), divisors(g)

    def test_branching(self):
        for (ab, i), row in self.layers.items():
            fixed, t = [1], 1
            for p in (5, 7, 11, 13, 17, 19):
                if curve["omitted"](*ab) % p == 0 or p <= i*i:
                    continue
                b = p if row[p] else p*p
                if b*t > LIMIT:
                    continue
                for d in fixed:
                    old = support(select(row, d, t))
                    left = support(select(row, d, b*t))
                    right = support(select(row, b*d, b*t))
                    self.assertIn(d, left)
                    self.assertIn(b*d, right)
                    self.assertTrue(left | right <= old)
                    self.assertTrue(all(n % p for n in left))
                    self.assertTrue(all(n % p == 0 for n in right))
                    self.assertEqual(row[b*d], row[b]*row[d])
                fixed += [b*d for d in fixed]
                t *= b
                for d, c in combinations(fixed, 2):
                    self.assertTrue(support(select(row, d, t)).isdisjoint(support(select(row, c, t))))

    def test_two_marks(self):
        # The two points on the first equation fail the earlier freedom test.
        for ab, marked, expected in (
            ((-1, 0), ((1, 0), (0, 0)), (17, -850, 238, -11900)),
            ((-1, 1), ((3, -5), (-1, 1)), (17, -850, -238, 11900)),
        ):
            row = self.layers[ab, 2]
            for p in (5, 7):
                grid = {(x, y) for x in range(p) for y in range(p)
                        if (x**3 + ab[0]*x + ab[1] - y*y) % p == 0}
                marks = {(x % p, y % p) for x, y in marked}
                self.assertEqual(len(marks), 2)
                self.assertTrue(marks <= grid)
                self.assertEqual(len(grid - marks) + row[p], p)
            self.assertEqual((row[5], row[25]), (0, -2))
            self.assertEqual(tuple(total(select(row, d, 175))[5*d-1] for d in (1, 25, 7, 175)),
                             expected)

    def test_missing_restrictions(self):
        row = self.layers[(-1, 1), 2]
        # Allowing a further factor 5 invalidates the factorization at 25.
        self.assertNotEqual(select(row, 5, 1), [row[5]*x for x in stride(row, 5)])
        # A zero factor does erase the original reading.
        self.assertFalse(any(select(row, 5, 5)))
        self.assertTrue(any(row))
        self.assertNotEqual(select(row, 25, 25), select(row, 25, 25*7))
        # Two branches need not exhaust the original support.
        self.assertTrue(support(row) - support(select(row, 1, 7)) - support(select(row, 7, 7)))

    def test_difference_and_inversion(self):
        for row in (*self.layers.values(), [0]+[(-1)**n*n**2 for n in range(1, LIMIT+1)]):
            for p in (2, 3, 5, 13):
                diff = [x-y for x, y in zip(row, stride(row, p))]
                m, delta = total(row), total(diff)
                for n in range(1, LIMIT+1):
                    self.assertEqual(m[n], delta[n] + spaced(m, p, n))
                for k in (1, 3, -3):
                    # After the last exception, k*delta(n) <= n^2 on this prefix.
                    last = max(n for n in range(LIMIT+1) if n == 0 or k*delta[n] > n*n)
                    c = max(k*x for x in m[:last+1])
                    for n in range(1, LIMIT+1):
                        self.assertLessEqual(k*m[n], (c+2*n)*n)


if __name__ == "__main__":
    unittest.main()
