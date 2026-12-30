"""Finite checks of the spacing restriction and signed descent inequalities."""

from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
from runpy import run_path
import unittest


base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-omission" / "readings.py"))
curve, omit, total, divisors, stride, spaced = (
    base[key] for key in ("curve", "omit", "total", "divisors", "stride", "spaced"))
LIMIT = curve["LIMIT"]


def primes(t):
    """The repeated-factor cases exercise the duplicate guard."""
    p = 2
    while t > 1:
        if t % p == 0:
            while t % p == 0:
                t //= p
            yield p
        p += 1


def by_spacings(f, t):
    result = [0] * len(f)
    for d in range(1, len(f)):
        if gcd(d, t) == 1:
            for n in range(d, len(f), d):
                result[n] += f[n // d]
    return result


def by_difference(f, t):
    passed = divisors(f)
    for p in primes(t):
        passed = [x - y for x, y in zip(passed, stride(passed, p))]
    return passed


def counts(t, n):
    return [0] + list(accumulate(int(gcd(t, i) == 1) for i in range(1, n + 1)))


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {}
        for ab in base["MODELS"]:
            f = list(curve["coefficients"](*ab))
            cls.rows[ab] = [f]
            for _ in range(3):
                cls.rows[ab].append(divisors(cls.rows[ab][-1]))

    def test_period(self):
        for t in range(1, 94):
            r = counts(t, 16 * t)
            for q in range(16):
                for b in range(t + 1):
                    self.assertEqual(r[q * t + b], q * r[t] + r[b])

    def test_packing(self):
        for b in range(1, 9):
            t = lcm(*range(1, b + 1))
            r = counts(t, t*t)
            used = set()
            for i in range(1, b + 1):
                self.assertEqual(i * r[t*t // i], t * r[t])
                for d in range(1, t*t // i + 1):
                    if gcd(t, d) == 1:
                        self.assertEqual(gcd(i*d, t), i)
                        self.assertNotIn(i*d, used)
                        used.add(i*d)
            self.assertEqual(sum(r[t*t // i] for i in range(1, b + 1)), len(used))
            self.assertLessEqual(len(used), t*t)
        # Without covering 5 the product 5 has two representations.
        self.assertEqual([(i, 5//i) for i in range(1, 6)
                          if 5 % i == 0 and gcd(6, 5//i) == 1], [(1, 5), (5, 1)])

    def test_doubling(self):
        for k in range(11):
            b = 1 << k
            r = lcm(*range(1, b + 1))
            y = [0] + [r // i for i in range(1, b + 1)]
            self.assertLessEqual(k*r, 2*sum(y))
            if k:
                self.assertLessEqual(r, 2*sum(y[b//2 + 1:]))

    def test_rounding(self):
        for t in (6, 12, 30, 60, 210, 2310, 30030):
            a = counts(t, 5 * t)
            k = t // (2*a[t])
            for n in range(t, 5*t):
                end = (n // t + 1) * t
                self.assertLessEqual(end, 2*n)
                self.assertLessEqual(2*k*a[n], end)
                self.assertLessEqual(k*a[n], n)

    def test_difference(self):
        for ab, rows in self.rows.items():
            for i, f in enumerate(rows):
                for t in (1, 2, 3, 4, 6, 30, 210, 2**4 * 7**2 * 23):
                    with self.subTest(curve=ab, layer=i, t=t):
                        self.assertEqual(by_spacings(f, t), by_difference(f, t))
        f = self.rows[-1, 1][0]
        self.assertEqual(omit(f, 6), f)
        self.assertNotEqual(by_spacings(f, 6), divisors(omit(f, 6)))
        self.assertEqual(by_spacings(f, 4), by_spacings(f, 2))

    def test_charge(self):
        for rows in self.rows.values():
            for f in rows:
                m = total(f)
                for r, t in ((2, 2), (3, 6), (5, 60), (6, 420)):
                    a = counts(t, LIMIT)
                    filtered = total(by_spacings(f, t))
                    for n in (*range(1, 71), 118, 245, 357, 999, LIMIT):
                        rest = sum(spaced(m, i, n) for i in range(2, n+1) if gcd(i, t) == 1)
                        self.assertEqual(m[n] + rest, filtered[n])
                        for sign in (-1, 1):
                            c = max([0] + [(sign * m[i] + i - 1)//i for i in range(1, n//r+1)])
                            self.assertLessEqual(sign * rest, c * n * a[n])

    def test_opposite_endpoints(self):
        f = self.rows[-1, 1][0]
        m = total(f)
        v = total(by_spacings(f, 6))
        a = counts(6, LIMIT)
        for n, k, i, old, keep, hits, back in (
                (30, -6, 6, -156, -38, 10, 2),
                (245, 256, 61, 235, -102, 82, -518)):
            self.assertEqual((m[n], v[n], a[n], m[i]), (old, keep, hits, back))
            self.assertLessEqual(2*abs(k*v[n]), n*n)
            self.assertLessEqual(2*a[n], n)
            self.assertGreater(k*m[n], n*n)
            self.assertLessEqual(3*i, n)
            self.assertGreater(-k*m[i], i)

    def test_search(self):
        checked = {-1: 0, 1: 0}
        for rows in self.rows.values():
            for f in rows:
                m = total(f)
                for r, t in ((3, 6), (5, 60), (6, 420)):
                    a = counts(t, LIMIT)
                    v = total(by_difference(f, t))
                    for n in range(1, LIMIT+1):
                        if not m[n]:
                            continue
                        sign = 1 if m[n] > 0 else -1
                        k = sign * (n*n // abs(m[n]) + 1)
                        c = n // (2*a[n])
                        if 2*abs(k*v[n]) <= n*n:
                            self.assertTrue(any(-k*m[i] > c*i for i in range(1, n//r+1)))
                            checked[sign] += 1
        self.assertGreater(min(checked.values()), 0)


if __name__ == "__main__":
    unittest.main()
