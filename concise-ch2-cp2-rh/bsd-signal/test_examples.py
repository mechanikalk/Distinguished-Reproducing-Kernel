"""Finite checks using the existing coefficient and signed scan readers.

These calculations supply no proof data to Lean.
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from runpy import run_path
import unittest


scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
layers, totals = scans["layers"], scans["totals"]
count, omitted = (scans["general"][key] for key in ("count", "omitted"))
primes = [p for p in scans["PRIMES"] if p < 100]


def contact(point):
    x, y = point
    slope = 3*x*x/(2*y)
    z = slope*slope-2*x
    return z, y+slope*(z-x)


def points():
    point = (Fraction(1), Fraction(3))
    for _ in range(6):
        point = contact(point)
        yield point


marks = tuple(points())


def cells(p, pairs):
    return {tuple(v.numerator * pow(v.denominator, -1, p) % p for v in point)
            for point in pairs}


def affine(p):
    return {(x, y) for x in range(p) for y in range(p) if (x**3+8-y*y) % p == 0}


def corrected(row, p, c, m):
    # Form the two actual scans with clearing p*m, then correct by m*c.
    assert all((p*m) % d == 0 for d in range(1, p+1))
    scan = [0] + [(p*m//d)*row[d] for d in range(1, p+1)]
    return totals(scan)[p]+m*c


def slices(row, d, t):
    def at(scale):
        return totals(v if n % scale == 0 and gcd(n//scale, t) == 1 else 0
                      for n, v in enumerate(row))
    return at(d), at(1)


class Signal(unittest.TestCase):
    def test_contact_thresholds(self):
        self.assertEqual(marks[0], (Fraction(-7, 4), Fraction(13, 8)))
        self.assertEqual(marks[1], (Fraction(31073, 2704), Fraction(5491823, 140608)))
        for i, (x, y) in enumerate(marks, 1):
            self.assertEqual(x**3+8, y*y)
            self.assertEqual(x.denominator & -x.denominator, 4**i)

    def test_signed_residue(self):
        for A, B in scans["CURVES"]:
            for p in primes:
                if omitted(A, B) % p == 0:
                    continue
                for j, row in enumerate(layers(A, B)):
                    for s in range(min(6, count(A, B, p))):
                        c = count(A, B, p)-1-s
                        for factor in (1, p+1, 2*p+3):
                            m = factor*lcm(*range(1, p))
                            self.assertEqual(gcd(m, p), 1)
                            value = corrected(row, p, c, m)
                            self.assertEqual(value % p, m*(j-s) % p)
                            self.assertEqual(value % p == 0, (j-s) % p == 0)

    def test_disjoint_and_repeated(self):
        p = 17
        first, other = cells(p, marks[:1]), cells(p, marks[1:2])
        self.assertEqual((first, other), ({(11, 8)}, {(14, 7)}))
        grid = affine(p)
        self.assertEqual(len(grid), 17)
        self.assertTrue(first | other <= grid)
        m = lcm(*range(1, p))
        self.assertEqual(m, 720720)
        row = layers(0, 8)[2]
        self.assertEqual(corrected(row, p, 0, m), 973191258)
        self.assertEqual([corrected(row, p, len(grid-h), m) % p
                          for h in (first, other, first | first, other | first)], [5, 5, 5, 0])

    def test_exception_and_clearing(self):
        p = 5
        both = cells(p, marks[:2])
        self.assertEqual(both, {(2, 1)})
        c = len(affine(p) - both)
        row = layers(0, 8)[2]
        m = lcm(*range(1, p))
        self.assertEqual(corrected(row, p, c, m) % p, 2)
        # Clearing with an extra factor of p destroys detection.
        self.assertEqual(corrected(row, p, c, m*p) % p, 0)

    def test_any_insertion_after_prime(self):
        seen = 0
        for p in primes:
            if omitted(0, 8) % p == 0 or any(x.denominator % p == 0 for x, _ in marks):
                continue
            if len(cells(p, marks)) < len(marks):
                continue
            seen += 1
            grid = affine(p)
            left, right = cells(p, marks[:3]), cells(p, marks[3:])
            self.assertTrue(left.isdisjoint(right))
            self.assertTrue(left | right <= grid)
            m = lcm(*range(1, p))
            for j, row in enumerate(layers(0, 8)):
                def residue(h):
                    return corrected(row, p, len(grid - h), m) % p
                self.assertEqual(residue(left), residue(right))
                self.assertEqual(residue(left) == 0, j == 3)
                for pair in left:
                    self.assertEqual(residue(left | {pair}) == 0, j == 3)
                    self.assertEqual(residue(right | {pair}) == 0, j == 4)
        self.assertGreater(seen, 0)

    def test_same_abscissa_opposite_sign(self):
        x, y = marks[0]
        pairs = cells(17, ((x, y), (x, -y)))
        self.assertEqual(len(pairs), 2)
        self.assertEqual(len({a for a, _ in pairs}), 1)
        self.assertEqual(corrected(layers(0, 8)[2], 17, len(affine(17)-pairs),
                                   lcm(*range(1, 17))) % 17, 0)

    def test_stopped_jump(self):
        for A, B in scans["CURVES"]:
            row = layers(A, B)[0]
            current = row
            for s in range(1, 5):
                current = scans["proper"](current)
                for p in primes:
                    k = p*(2**s)
                    if k <= scans["LIMIT"] and omitted(A, B) % p:
                        self.assertEqual(current[k], row[p]+s*s)

    def test_count_selects_active_branch(self):
        seen = set()
        for A, B in scans["CURVES"]:
            rows = layers(A, B)
            current = rows[0]
            for i in range(1, 5):
                current = scans["proper"](current)
                k = 2**i - 1
                for p in primes:
                    if p <= i*i or p*p > scans["LIMIT"] or omitted(A, B) % p == 0:
                        continue
                    c = count(A, B, p) - k - 1
                    if c < 0:
                        continue
                    jump = current[p * (k+1)]
                    self.assertEqual(p+i-k-c, rows[i][p])
                    self.assertEqual(jump-i*(i-1), rows[i][p])
                    square = (c == p+i-k)
                    seen.add(square)
                    if square:
                        self.assertLess(rows[i][p*p], 0)
                    else:
                        self.assertNotEqual(rows[i][p], 0)
        self.assertEqual(seen, {False, True})

    def test_before_cutoff(self):
        branches = set()
        for j in scans["DEPTHS"]:
            row = layers(0, 8)[j]
            for r in (0, 1, 3, 5, 9, 13, 20):
                for p in primes:
                    if p <= max(3, r, j*j) or p*p > scans["LIMIT"]:
                        continue
                    d = p if row[p] else p*p
                    self.assertNotEqual(row[d], 0)
                    branches.add(d == p)
                    t = d*lcm(*range(1, r+1))
                    R, U = slices(row, d, t)
                    self.assertEqual(R[:r+1], (0,)*(r+1))
                    self.assertEqual(U[:r+1], tuple(range(r+1)))
        self.assertEqual(branches, {False, True})

    def test_first_visible_reversals(self):
        r, p = 9, 17
        R, U = slices(layers(0, 8)[1], p, p*lcm(*range(1, r+1)))
        observed = []
        for a in (-3, -1, 0, 1, 3):
            i = next(i for i in range(1, len(R)) if U[i] < a*R[i])
            self.assertGreater(i, r)
            observed.append((i, U[i], R[i]))
        self.assertEqual(observed, [(31, -49, 15), (23, -9, 7), (22, -4, 6),
                                    (21, 2, 5), (20, 8, 4)])


if __name__ == "__main__":
    unittest.main()
