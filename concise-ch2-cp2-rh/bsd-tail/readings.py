"""Finite checks of the negative coefficient bound. No decay assumption is tested."""

from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path
import unittest


omission = run_path(str(Path(__file__).resolve().parents[1] / "bsd-omission" / "readings.py"))
curve, omit, total, divisors, spaced = (
    omission[name] for name in ("curve", "omit", "total", "divisors", "spaced"))
LIMIT = curve["LIMIT"]


def triangle(d, n):
    q = n//d
    return q*(n+1) - d*q*(q+1)//2


def first_hit(h):
    return next(((n, v) for n, v in enumerate(total(divisors(h)))
                 if n and 4*v <= n*n), None)


def price(g, b, n, multiple):
    return sum(max(-g[d], 0)*(multiple//d) for d in range(b+1, n+1))


class Readings(unittest.TestCase):
    def test_triangles(self):
        ones = total([0]+[1]*LIMIT)
        for n in (*range(128), 217, 961, LIMIT):
            self.assertEqual(2*triangle(1, n), n*n+n)
            for d in range(1, n+3):
                v = sum(n+1-i*d for i in range(1, n//d+1))
                self.assertEqual(v, triangle(d, n))
                self.assertEqual(v, spaced(ones, d, n))
                self.assertLessEqual(d*v, n*n)

    def test_fold_and_price(self):
        multiple = lcm(*range(1, LIMIT+1))
        hits = 0
        for model in omission["MODELS"]:
            f = curve["coefficients"](*model)
            for t in (1, 6*7, 13*37*61):
                g = omit(f, t)
                for b, extra in ((1, 1), (10, 1), (20, 23*29), (60, 1)):
                    u = extra*lcm(*range(1, b+1))
                    h = omit(g, u)
                    self.assertEqual(h, omit(f, u*t))
                    self.assertEqual(h[1:b+1], [1]+[0]*(b-1))
                    self.assertTrue(all(y in (0, x) for x, y in zip(g, h)))
                    values = total(divisors(h))
                    cost = 0
                    for n in range(1, LIMIT+1):
                        if n > b:
                            cost += max(-g[n], 0)*(multiple//n)
                        else:
                            self.assertEqual(values[n], triangle(1, n))
                        if n <= 64 or n in (217, 961, LIMIT):
                            folded = sum(h[d]*triangle(d, n) for d in range(1, n+1))
                            self.assertEqual(values[n], folded)
                        self.assertLessEqual(multiple*(triangle(1, n)-values[n]), n*n*cost)
                        if 4*values[n] <= n*n:
                            hits += 1
                            self.assertGreater(n, b)
                            self.assertGreaterEqual(4*cost, multiple)
        self.assertGreater(hits, 0)

    def test_disjoint_intervals(self):
        g = omit(curve["coefficients"](0, 217**3), 13*37*61)
        b = 1
        for n, v in ((60, 899), (207, 10660), (961, 230689)):
            h = omit(g, lcm(*range(1, b+1)))
            self.assertEqual(first_hit(h), (n, v))
            self.assertEqual(v, sum(h[d]*triangle(d, n) for d in range(1, n+1)))
            mass = sum(Fraction(max(-g[d], 0), d) for d in range(b+1, n+1))
            self.assertGreaterEqual(4*mass, 1)
            common = lcm(*range(1, n+1))
            for multiple in (common, 7*common):
                self.assertEqual(price(g, b, n, multiple), mass*multiple)
            b = n

    def test_both_grid_outputs(self):
        removal = run_path(str(Path(__file__).resolve().parents[1] / "bsd-removal" / "readings.py"))
        first, free = removal["P"], removal["Q"]
        third = removal["tangent"](*first)
        other = free[0], -free[1]
        candidates = (free, third, other)
        grid, cell = removal["grid"], removal["cell"]
        self.assertEqual([sum(grid(19)-{cell(first, 19), cell(pt, 19)}) for pt in candidates],
                         [4218, 4235, 4123])
        for p in removal["general"]["PRIMES"]:
            if p > 139 or removal["MASK"] % p == 0 or 65 % p == 0:
                continue
            before = grid(p)-{cell(first, p)}
            ids = [cell(point, p) for point in candidates]
            if len(set(ids)) < 3 or cell(first, p) in ids:
                continue
            self.assertTrue(set(ids) <= before)
            after = [before-{i} for i in ids]
            self.assertEqual({len(v) for v in after}, {len(before)-1})
            self.assertEqual([sum(before)-sum(v) for v in after], ids)
            self.assertEqual(len({sum(v) for v in after}), 3)
        self.assertEqual(cell(first, 131), cell(third, 131))

    def test_controls(self):
        # Paying the required amount does not force an endpoint to pass.
        f = curve["coefficients"](0, 1)
        self.assertEqual(f[7], -4)
        self.assertGreater(4*price(f, 1, 7, 420), 420)
        self.assertIsNone(first_hit(f))
        self.assertIsNone(first_hit([0, 1]+[0]*99))
        # Without covering the prefix through ten, the first hit can lie inside it.
        self.assertEqual(first_hit(curve["coefficients"](-1, 1)), (10, 25))
        # A signed test row distinguishes the upper test from an absolute bound.
        self.assertEqual(first_hit([0, 1, -8]), (2, -5))


if __name__ == "__main__":
    unittest.main()
