"""Finite arithmetic checks. These are independent of the Lean replay."""
from fractions import Fraction
from itertools import accumulate
from math import ceil, gcd, lcm
from pathlib import Path
from runpy import run_path
import unittest

scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
layers, totals, full = (scans[name] for name in ("layers", "totals", "full"))
count, omitted = (scans["general"][name] for name in ("count", "omitted"))


def mass(M):
    return tuple(accumulate((Fraction(M[i], i*(i+1)*(i+2)) for i in range(1, len(M))),
                            initial=Fraction(0)))


def tune(value):
    return (-1 if value > 0 else 1)*ceil(4/abs(value))


def cut(M, r):
    prefix = M[:r+1] + (0,)*(len(M)-r-1)
    return (0,) + tuple(prefix[i]-2*prefix[i-1]+(prefix[i-2] if i > 1 else 0)
                        for i in range(1, len(M)))


def first_linear(M, r, j):
    return next(i for i in range(r+1, len(M)) if j*M[i] > r*i)


class Excursion(unittest.TestCase):
    def test_two_equations(self):
        # One actual mark at p = 7 on each equation. No independence
        # or infinite growth premise is inferred from these scans.
        for A, B, x, y, n, value in [(0, 8, 1, 3, 61, -65), (-1, 1, 0, 1, 44, -47)]:
            self.assertEqual(x**3+A*x+B, y*y)
            p = 7
            affine = {(u, v) for u in range(p) for v in range(p)
                      if (u**3+A*u+B-v*v) % p == 0}
            affine.remove((x, y))
            self.assertEqual(len(affine), 10)
            G = layers(A, B)[1]
            self.assertEqual(len(affine)+G[p], p)
            M = totals(G)
            self.assertEqual(mass(M[:5])[4], Fraction(19, 40))
            self.assertEqual(next(i for i in range(5, len(M)) if -9*M[i] > 4*i and
                                  (-9*M[i])**2 > i**3), n)
            self.assertEqual(M[n], value)
            self.assertGreater((-9*M[n])**2, n**3)

    def test_first_square(self):
        G = layers(0, 8)[0]
        self.assertEqual((count(0, 8, 5), G[5], G[25]), (6, 0, -5))
        M = totals(G)
        self.assertEqual(mass(M[:26])[25], Fraction(21107, 77805))
        self.assertEqual(first_linear(M, 25, -15), 26)
        self.assertEqual(M[26], -156)

    def test_window_and_clearing(self):
        for A, B in scans["CURVES"]:
            for i, G in enumerate(layers(A, B)[:5]):
                M = totals(G[:150])
                S = mass(M)
                for d in range(1, len(M)):
                    if not G[d]:
                        continue
                    self.assertTrue(any(S[max(1, d-3):d+1]))
                for p in scans["PRIMES"]:
                    if p*p >= len(M) or omitted(A, B) % p == 0:
                        continue
                    c = count(A, B, p)-1-i
                    self.assertEqual(c + G[p], p)
                    if c == p and p > i*i:
                        self.assertLess(G[p*p], 0)
                L = 1
                for r in range(1, len(M)):
                    L = lcm(L, r*(r+1)*(r+2))
                    self.assertEqual((L*S[r]).denominator, 1)
                    if S[r]:
                        j = tune(S[r])
                        self.assertLessEqual(j*S[r], -4)
                        self.assertTrue(abs(j) == 1 or abs(j*S[r]) <= 8)

    def test_split_and_sign(self):
        for A, B in scans["CURVES"]:
            for G in layers(A, B)[:4]:
                M = totals(G[:120])
                S = mass(M)
                for r in [1, 2, 4, 9, 16, 40]:
                    H = cut(M, r)
                    self.assertEqual(totals(H), M[:r+1]+(0,)*(len(M)-r-1))
                    self.assertEqual(sum(Fraction(H[i], i) for i in range(1, r+3)), 2*S[r])
                    R = tuple(a-b for a, b in zip(G, H))
                    self.assertEqual(tuple(a+b for a, b in zip(totals(full(H)), totals(full(R)))),
                                     totals(full(G[:len(M)])))
                    if not S[r]:
                        continue
                    j = tune(S[r])
                    for n, v in enumerate(totals(full(R))):
                        if j*v <= n*n:
                            continue
                        for k in range(1, 4):
                            c = r//k**k
                            self.assertTrue(any(j*M[i] > 0 and (j*M[i])**k > c*i**(2*k-1)
                                                for i in range(r+1, n+1)))

    def test_harmonic_charge(self):
        for n in range(1, 1000):
            self.assertLessEqual((n+1)*(n+2), 6*n*n)
            self.assertLessEqual(Fraction(1, n)-Fraction(6*n*n, n*(n+1)*(n+2)), 0)

    def test_removing_the_unit(self):
        for G in layers(-7, 10)[:3]:
            for r, d in [(2, 3), (4, 5), (8, 11)]:
                t = lcm(*range(1, r+1), d)
                U = tuple(x if gcd(i, t) == 1 else 0 for i, x in enumerate(G))
                R = tuple(x if i % d == 0 and gcd(i//d, t) == 1 else 0
                          for i, x in enumerate(G))
                for a in [-7, 0, 10]:
                    Y = tuple(u-a*x for u, x in zip(U, R))
                    self.assertEqual(Y[1:r+1], (1,)+(0,)*(r-1))
                    V = (0, 0)+Y[2:]
                    for n, (v, y) in enumerate(zip(totals(full(V)), totals(full(Y)))):
                        self.assertEqual(2*(y-v), n*n+n)
                        if n and 4*y <= n*n:
                            self.assertGreater(-4*v, n*n)


if __name__ == "__main__":
    unittest.main()
