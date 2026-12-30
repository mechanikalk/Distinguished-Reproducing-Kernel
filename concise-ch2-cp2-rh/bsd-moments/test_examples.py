"""Exact finite checks for moments, signed loss and intersections at two layers."""

from fractions import Fraction
from itertools import accumulate
from math import comb, gcd, prod
from pathlib import Path
from runpy import run_path
import unittest


ROOT = Path(__file__).resolve().parents[1]
read = run_path(str(ROOT / "bsd-intersections/readings.py"))
third = run_path(str(ROOT / "bsd-intersections/corners.py"))["third"]
filtered = run_path(str(ROOT / "bsd-descent/readings.py"))["by_spacings"]
full, proper, totals = read["full"], read["proper"], read["totals"]
LIMIT = read["LIMIT"]


def spaced(row, n, m):
    """Sum the actual terms of the stretched row up to n."""
    return sum((n+1-m*i)*row[i] for i in range(1, n//m+1))


def removed(order):
    counts = (0,) + (1,)*LIMIT
    for _ in range(order):
        counts = proper(counts)
    return tuple(0 if later else now for now, later in zip(counts, proper(counts)))


def adjacent(row, d):
    """Keep the cofactor mask fixed at 2d before aligning the two slices."""
    t = 2*d

    def sliced(scale):
        return tuple(x if m % scale == 0 and gcd(m//scale, t) == 1 else 0
                     for m, x in enumerate(row))

    lower, upper = sliced(d), sliced(t)
    gap = tuple(x-(lower[m//2] if m % 2 == 0 else 0) for m, x in enumerate(upper))
    return lower, upper, gap


class Moments(unittest.TestCase):
    def test_adjacent_slice_difference(self):
        signs = set()
        for curve in read["CURVES"]:
            layers = read["layers"](*curve)
            for i in (0, 1, 2, 4):
                h, g = layers[i:i+2]
                for s in range(9):
                    d, t = 2**s, 2**(s+1)
                    _, _, gap = adjacent(g, d)
                    self.assertEqual(gap[t], h[t])
                    self.assertEqual(h[t], comb(i+s, s+1))
                    self.assertEqual(any(gap), i > 0)
                    for m, value in enumerate(gap):
                        # Independently locate the exact power of two in m.
                        want = h[t]*g[m//t] if (m & -m) == t else 0
                        self.assertEqual(value, want, (curve, i, s, m))
                        signs.add((value > 0) - (value < 0))
        self.assertEqual(signs, {-1, 0, 1})

    def test_adjacent_signed_totals(self):
        for curve in read["CURVES"]:
            layers = read["layers"](*curve)
            for i in (0, 1, 2, 4):
                h, g = layers[i:i+2]
                for d in (1, 2, 4, 16, 64):
                    t = 2*d
                    lower, upper, gap = adjacent(g, d)
                    left, right = totals(upper), totals(gap)
                    rough = tuple(x if gcd(m, t) == 1 else 0 for m, x in enumerate(g))
                    # Include all remainders across several periods, then
                    # check later endpoints on both sides of a multiple.
                    for n in (*range(3*t+1), 5*t-1, 5*t, 5*t+1, LIMIT-1, LIMIT):
                        self.assertEqual(right[n], left[n]-spaced(lower, n, 2))
                        self.assertEqual(right[n], h[t]*spaced(rough, n, t), (curve, i, d, n))

    def test_unchanged_intersections_and_signed_difference(self):
        # Use the same cubic for both measurements. Compare the
        # denominator condition on each point before intersecting.
        point = (Fraction(1), Fraction(3))
        xs = []
        for _ in range(5):
            xs.append(point[0])
            point = third(0, 8, point, point)
        self.assertEqual(xs[1], Fraction(-7, 4))
        h, g = read["layers"](0, 8)[1:3]
        for d in (2, 8, 32, 128):
            def members(k):
                return {x for x in xs if x.denominator % k == 0}

            self.assertTrue(members(d))
            self.assertLess(len(members(d)), len(xs))
            self.assertEqual(members(d), members(2*d))
            gap = adjacent(g, d)[2]
            self.assertEqual(gap[2*d], h[2*d])
            self.assertGreater(gap[2*d], 0)
        gap = adjacent(g, 2)[2]
        self.assertEqual([gap[i] for i in (4, 12, 28)], [1, 2, -2])
        self.assertEqual(totals(gap)[244:246], (3520, 3536))

    def test_power_step(self):
        for k in (1, 2, 3, 5, 9):
            branches = set()
            for a in range(1, 12):
                for r in range(a):
                    for s in ((0,) if r == 0 else (0, 1, 7, 2*k*a, 8*k*a)):
                        for x in (0, 1, 2, 5):
                            # Smallest integer budget satisfying both hypotheses.
                            scale = r*k**k
                            b = max((s**k + scale-1)//scale if scale else 0,
                                    a**(k-1)*x**k)
                            c = k**k*b
                            t = s+x
                            self.assertLessEqual(s**k, r*c)
                            self.assertLessEqual(a**(k-1)*x**k, b)
                            self.assertLessEqual(t**k-s**k, k*x*t**(k-1))
                            if x:
                                branches.add(t <= k*a*x)
                            if t <= k*a*x:
                                self.assertLessEqual(t**k-s**k, c)
                            else:
                                self.assertGreater(a, 1)
                                self.assertLessEqual((a-1)*t**k, a*s**k)
                                self.assertLessEqual(a*r, (a-1)*(r+1))
                            self.assertLessEqual(t**k, (r+1)*c)
            self.assertEqual(branches, {True, False})

    def test_signed_interpolation(self):
        signs = set()
        for row in read["layers"](-1, 1)[:3]:
            sums = totals(row)
            for n in (0, 1, 30, 145, 245, LIMIT):
                for m in range(1, n+3):
                    q, h = divmod(n, m)
                    left, right = sums[max(0, q-1)], sums[q]
                    value = spaced(row, n, m)
                    signs.add((value > 0) - (value < 0))
                    self.assertEqual(value, (m-1-h)*left + (h+1)*right)
                    for j in (-3, 2):
                        cap = max(0, j*left, j*right)
                        self.assertLessEqual(j*value, m*cap)
        self.assertEqual(signs, {-1, 0, 1})

    def test_sparse_signed_cost(self):
        for f in (read["layers"](-1, 1)[0], read["layers"](0, 8)[1]):
            sums = totals(f)
            for r, mask in ((3, 6), (5, 60)):
                passed = totals(filtered(f, mask))
                for n in (1, 30, 145, 245, LIMIT):
                    keep = [a for a in range(1, n+1) if gcd(a, mask) == 1]
                    self.assertEqual(keep[0], 1)
                    terms = [(a, spaced(f, n, a)) for a in keep[1:]]
                    self.assertEqual(passed[n], sums[n]+sum(x for _, x in terms))
                    for j in (-6, 4):
                        for k in (1, 2, 4):
                            b = 2*k-1
                            # Select the least nonnegative c on this finite prefix.
                            c = max(((max(0, j*sums[i])**k+i**b-1)//i**b
                                     for i in range(1, n//r+1)), default=0)
                            bound = c*n**b
                            # Spacing one is counted. Its term is already set aside.
                            cap = signed = 0
                            for hits, (a, value) in enumerate(terms, 2):
                                q = n//a
                                self.assertLessEqual(r*q, n)
                                x = a*max(0, j*sums[q-1], j*sums[q])
                                self.assertLessEqual(a**(k-1)*x**k, bound)
                                signed += j*value
                                cap += x
                                self.assertLessEqual(signed, cap)
                                self.assertLessEqual(cap**k, hits*k**k*bound)
                            self.assertEqual(signed, j*(passed[n]-sums[n]))

    def test_opposite_sign_at_square_power(self):
        # Here the hit count is checked directly at each endpoint. These
        # finite masks make no assertion about a limiting density.
        f = read["layers"](0, 8)[0]
        sums = totals(f)
        mask = prod(q for q in read["PRIMES"] if q != 5)
        passed = totals(filtered(f, mask))
        for n, j, old, new, hits in ((155, 34, 722, -278, 4), (979, -383, -2503, 1152, 5)):
            keep = [a for a in range(1, n+1) if gcd(a, mask) == 1]
            self.assertEqual((sums[n], passed[n], len(keep)), (old, new, hits))
            self.assertLessEqual(16*hits, n)
            self.assertLessEqual(2*abs(j*new), n*n)
            self.assertGreater(j*old, n*n)
            ends = {i for a in keep[1:] for i in (n//a-1, n//a) if i > 0}
            self.assertTrue(any(4*i <= n and -j*sums[i] > 0 and (-j*sums[i])**2 > i**3
                                for i in ends))

    def test_stride_and_square(self):
        for s in range(7):
            d = 2**s
            row = removed(s)
            self.assertEqual(row[:d+1], (0,)*d+(1,))
            for _ in range(4):
                row = full(row)
                self.assertGreaterEqual(min(row[d::d]), 1)
                for n, (u, v) in enumerate(zip(accumulate(row), totals(row))):
                    self.assertLessEqual(n, d*(u+1))
                    self.assertLessEqual(n*n, 2*d*(v+n))
                    if n >= 4*d:
                        self.assertLessEqual(n*n, 4*d*v)

    def test_uniform_loss(self):
        # Exercise the finite comparison with one signed input at all
        # depths. Only endpoints meeting the size hypothesis qualify.
        source = [0]*(LIMIT+1)
        source[1], source[2], source[4], source[8] = 1, -6, 12, -8
        for s in range(4):
            d = 2**s
            k = 8*d
            keep = removed(s)
            rest = tuple(x-y for x, y in zip(source, keep))
            original = source
            for depth in (1, 2, 3):
                keep, rest, original = map(full, (keep, rest, original))
                qualified = 0
                for n, (u, v, w) in enumerate(zip(*map(totals, (keep, rest, original)))):
                    self.assertEqual(u+v, w)
                    if n >= 4*d and k*abs(w) <= n*n:
                        qualified += 1
                        self.assertLessEqual(k*v+n*n, 0)
                        self.assertGreater(2*k*abs(v), n*n)
                self.assertGreater(qualified, 0, (s, depth))

    def test_intersections_on_sampled_chords(self):
        # Closure here tests only the lines in this finite sample. It
        # cannot establish closure or independence for the whole curve.
        def at(k, x):
            return (k*x).numerator % 2 == 1

        u = Fraction(9, 4), Fraction(19, 8)
        x = Fraction(1, 4), Fraction(23, 8)
        for k in (4, 16, 64):
            self.assertTrue(at(k, u[0]) and not at(2*k, u[0]))
            self.assertTrue(at(k, x[0]) and not at(2*k, x[0]))
            chords = []
            for sign in (-1, 1):
                other = x[0], sign*x[1]
                z = third(-7, 10, u, other)
                self.assertTrue(at(2*k, z[0]))
                self.assertEqual(third(-7, 10, z, u), other)
                chords.append({u[0], x[0], z[0]})
            self.assertNotEqual(*chords)
            sample = sorted(set.union(*chords))
            shallow = {a for a in sample if at(k, a)}
            deep = {a for a in sample if at(2*k, a)}
            self.assertEqual((len(shallow), len(deep)), (4, 2))
            # Record both signs at each abscissa. Any two distinct
            # positions of a tested chord force the third.
            families = []
            for mask in range(1 << len(sample)):
                family = {a for i, a in enumerate(sample) if mask & (1 << i)}
                if u[0] in family and all(len(family & line) != 2 for line in chords):
                    families.append(family)
            self.assertGreater(len(families), 1)
            for left in families:
                for right in families:
                    self.assertEqual(left & shallow <= right & shallow, left & deep <= right & deep)
                    self.assertEqual(left & shallow < right & shallow, left & deep < right & deep)
            u, x = third(-7, 10, u, u), third(-7, 10, x, x)


if __name__ == "__main__":
    unittest.main()
