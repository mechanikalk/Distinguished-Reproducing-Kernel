"""Small finite checks on the existing equations. No eventual claim uses them."""

from math import gcd, lcm
from pathlib import Path
from runpy import run_path
import unittest


scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
layers, totals, primes = (scans[k] for k in ("layers", "totals", "PRIMES"))
curves = scans["CURVES"]


def by_edges(a, b, n, reverse):
    """For each index choose its first or last prime edge."""
    out = [0, 1]
    mask = scans["general"]["omitted"](a, b)
    for i in range(2, n + 1):
        choices = [p for p in primes if p <= i and i % p == 0]
        p = choices[-1] if reverse else choices[0]
        if mask % p == 0:
            out.append(0)
            continue
        affine = sum((x**3 + a*x + b - y*y) % p == 0 for x in range(p) for y in range(p))
        m = i // p
        prior = out[m // p] if m % p == 0 else 0
        out.append((p - affine)*out[m] - p*prior)
    return tuple(out)


def spacing(row, n, d):
    """Double sum through n after spacing every input by d."""
    return sum((n + 1 - d*i)*row[i] for i in range(1, n // d + 1))


def filtered(row, t):
    """Perform a divisor pass, restricting only its spacings."""
    return tuple(sum(row[i // d] for d in range(1, i+1) if i % d == 0 and gcd(t, d) == 1)
                 for i in range(len(row)))


class Inversion(unittest.TestCase):
    def test_joint_reading(self):
        for a, b in curves:
            rows = layers(a, b)
            for reverse in (False, True):
                candidate = by_edges(a, b, 80, reverse)
                for i in range(4):
                    self.assertEqual(candidate, rows[i][:81])
                    self.assertEqual(totals(candidate)[2], 2 + i)
                    for p in primes:
                        if p > 80:
                            break
                        for j in range(4):
                            self.assertEqual(candidate[p] == rows[j][p], i == j)
                    for n in (1, 7, 18, 41):
                        clear = lcm(*range(1, n+1))
                        weighted = lambda r: totals(
                            [0] + [r[k]*(clear // k) for k in range(1, n+1)])
                        self.assertEqual(weighted(candidate), weighted(rows[i]))
                    candidate = filtered(candidate, 1)

    def test_prime_intersections(self):
        for curve in curves:
            for row in layers(*curve)[:3]:
                f = row[:51]
                for t in (1, 2, 6, 10, 25, 210):
                    old = filtered(f, t)
                    for p in (2, 3, 5, 7, 11):
                        new = filtered(f, p*t)
                        for n in range(51):
                            for d in (1, 2, 3, 5, 6, 17, 55):
                                v = spacing(old, n, d)
                                if t % p:
                                    v -= spacing(old, n, d*p)
                                self.assertEqual(spacing(new, n, d), v)

    def test_same_endpoint(self):
        for curve in curves:
            for row in layers(*curve)[:3]:
                f = row[:51]
                passed = scans["full"](f)
                for n in range(1, 51):
                    l = lcm(*range(1, n+1))
                    cost = sum(abs(spacing(passed, n, d)) for d in range(1, n+1))
                    self.assertEqual(filtered(f[:n+1], l), f[:n+1])
                    self.assertLessEqual(abs(totals(f)[n]), cost)
                    for t in (1, n, n*n, 2*n+1, l):
                        y = filtered(f[:n+1], t)
                        for d in (1, 2, 4, 7, 12, n, n+1):
                            price = sum(abs(spacing(passed, n, i)) for i in range(d, n+1, d)
                                        if (d*t) % i == 0)
                            self.assertLessEqual(abs(spacing(y, n, d)), price)

    def test_sign_loss(self):
        f, g = layers(0, 8)[:2]
        x = [0] + [spacing(g, 8, d) for d in range(1, 9)]
        self.assertEqual(x[1:], [28, 16, 9, 6, 4, 3, 2, 1])
        self.assertEqual(totals(f)[8], 0)
        self.assertEqual(x[1] - x[2] - x[3] + x[6] - x[5] - x[7], 0)
        self.assertEqual(sum(abs(t) for t in x), 69)
        self.assertEqual(totals(f)[9], -3)

    def test_exception_and_harmonic_cost(self):
        for curve in curves:
            for f in [row[:81] for row in layers(*curve)[:3]]:
                passed = scans["full"](f)
                raw = totals(passed)
                for n in range(1, 81):
                    l = lcm(*range(1, n+1))
                    h = sum(l // i for i in range(1, n+1))
                    for factor in (1, 3, n+1):
                        self.assertEqual(factor*h, sum((factor*l) // i for i in range(1, n+1)))
                    for m, r in ((1, 1), (5, 0), (7, 4)):
                        c = max([0] + [m*abs(raw[i]) for i in range(1, n+1)
                                       if m*abs(raw[i]) > r*i*i])
                        for d in range(1, n+1):
                            self.assertLessEqual(d*m*abs(spacing(passed, n, d)), r*n*n + d*c*n)
                        self.assertLessEqual(l*m*abs(totals(f)[n]), (h*r + l*c)*n*n)


if __name__ == "__main__":
    unittest.main()
