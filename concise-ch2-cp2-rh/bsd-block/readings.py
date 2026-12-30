"""Finite checks of weight formulas, growth at prime powers and the middle sum."""

from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
import unittest


omission = run_path(str(Path(__file__).resolve().parents[1] / "bsd-omission" / "readings.py"))
curve, omit, total, divisors, spaced = (
    omission[name] for name in ("curve", "omit", "total", "divisors", "spaced"))
weights = omission["affine"]["weights"]
LIMIT = curve["LIMIT"]
FACTORS = [[] for _ in range(LIMIT+1)]
for p in curve["PRIMES"]:
    for n in range(p, LIMIT+1, p):
        FACTORS[n].append(p)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.samples = {}
        for model in omission["MODELS"]:
            for t in (1, 5*7*13):
                f = omit(curve["coefficients"](*model), t)
                rows = []
                for _ in range(6):
                    rows.append((f, weights(f)))
                    f = divisors(f)
                cls.samples[model, t] = rows

    def test_compact_projection(self):
        from fractions import Fraction

        def reciprocal(value):
            return Fraction(1)/value if value else Fraction(0)

        def compact(point, probe):
            return (1 + point[0]*probe[0] + point[1]*probe[1])**3

        for a, b in omission["MODELS"]:
            for p in curve["PRIMES"]:
                if p > 31:
                    break
                hits = 0
                for cell in range(1, p*p+1):
                    y, x = divmod(cell-1, p)
                    point = (x-1, y)
                    ke = compact(point, (1, 0))
                    kf = compact(point, (0, 1))
                    ell = reciprocal((1-point[1])**3)
                    self.assertEqual(ell == 0, y == 1)
                    # Complete both divisions over the rationals before reducing.
                    midpoint = (kf + reciprocal(ell))/2
                    v = (midpoint-1)/3
                    self.assertEqual(v, y*y)
                    error = ke + a*x + b - v
                    self.assertEqual(error, curve["error"](a, b, x, y))
                    hit = error**2 % p == 0
                    self.assertEqual(hit, (x**3 + a*x + b) % p == y*y % p)
                    hits += hit
                self.assertEqual(1+hits, curve["count"](a, b, p), (a, b, p))

    def test_prime_edges(self):
        for (model, t), rows in self.samples.items():
            mask = curve["omitted"](*model)*t
            f, _ = rows[0]
            for n in range(2, LIMIT+1):
                for p in FACTORS[n]:
                    m = n//p
                    expected = 0
                    if mask % p:
                        expected = f[p]*f[m] - (p*f[m//p] if m % p == 0 else 0)
                    self.assertEqual(f[n], expected, (model, t, p, m))

        # Passing the same two columns through distinct primes loses commutativity.
        model = (-1, 1)
        def serial(p, q):
            u = v = 1
            for prime in (p, q):
                v -= curve["count"](*model, prime)*u
                u = prime*u + v
            return u, v

        self.assertEqual(serial(5, 7), (3, 17))
        self.assertEqual(serial(7, 5), (1, 21))
        f, _ = self.samples[model, 1][0]
        self.assertEqual((f[5]*f[7], f[7]*f[5], f[35]), (8, 8, 8))

    def test_prime_powers(self):
        for (model, t), rows in self.samples.items():
            mask = curve["omitted"](*model)*t
            for _, w in rows:
                self.assertEqual(w[1], 1)
            for p in curve["PRIMES"]:
                kept = mask % p != 0
                count = curve["count"](*model, p) if kept else None
                d = p
                while d <= LIMIT:
                    expected = d
                    if kept:
                        expected = count-1 if d == p else (d//p)*count
                    self.assertEqual(rows[0][1][d], expected, (model, t, p, d))
                    for j, (_, w) in enumerate(rows):
                        self.assertLessEqual(abs(w[d]), 3*2**j*d)
                        if j:
                            prev = rows[j-1][1]
                            self.assertEqual(w[d], prev[d]-prev[d//p])
                    d *= p

    def test_multiplicativity(self):
        for sample, rows in self.samples.items():
            for j, (_, w) in enumerate(rows):
                with self.subTest(sample=sample, depth=j):
                    for a in range(1, isqrt(LIMIT)+1):
                        for b in range(a, LIMIT//a+1):
                            if gcd(a, b) == 1:
                                self.assertEqual(w[a*b], w[a]*w[b])

    def test_growth(self):
        for (model, t), rows in self.samples.items():
            mask = curve["omitted"](*model)*t
            ceilings = {p: min(p, curve["count"](*model, p)-1)
                        for p in curve["PRIMES"] if mask % p}
            for n in range(2, LIMIT+1):
                factors = FACTORS[n]
                if not all(p in ceilings for p in factors):
                    continue
                s = min(ceilings[p] for p in factors)
                for j, (_, w) in enumerate(rows):
                    if j > s:
                        break
                    # The largest admissible r tests all smaller r since w[m] is nonnegative.
                    r = s-j
                    for p in factors:
                        m = n//p
                        self.assertGreaterEqual(w[m], 0)
                        self.assertGreaterEqual(w[n], r*w[m], (model, t, j, p, m))
        # A restriction at 19 alone cannot control a cofactor of negative weight.
        w = self.samples[(0, 217**3), 1][3][1]
        self.assertEqual((w[19], w[2], w[38]), (24, -1, -24))
        self.assertLess(w[38], w[2])

    def test_middle_sum(self):
        for sample, rows in self.samples.items():
            for j, (f, w) in enumerate(rows):
                m = total(f)
                for n in (*range(2, 129), 169, 217, 361, 625, 961, 997, LIMIT):
                    index = n*(n+1)*(n+2)//6
                    middle = sum(w[d]*spaced(m, d, n) for d in range(2, n))
                    self.assertEqual(index-middle, m[n]+w[n], (sample, j, n))


if __name__ == "__main__":
    unittest.main()
