"""Finite comparisons of the same signed scans, separate from the Lean proof."""
from itertools import accumulate
from math import gcd
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-moving-support"))
try:
    from test_support_totals import CURVE, END, PRIMES, keep, layers, spaced, total
finally:
    sys.path.pop(0)


def rough(r, row):
    return tuple(x if gcd(d, r) == 1 else 0 for d, x in enumerate(row))


def strip(r, t):
    while (shared := gcd(t, r)) > 1:
        t //= shared
    return t


class PolynomialTotals(unittest.TestCase):
    def test_strip_repeated_and_composite_factors(self):
        self.assertEqual(strip(55, 5**4 * 7**2 * 11**2 * 13), 7**2 * 13)
        for row in layers(CURVE):
            for r in (1, 6, 55, 121):
                for t in (1, 4, 35, 455, 5**4 * 7**2 * 11**2 * 13):
                    a = strip(r, t)
                    self.assertTrue(1 <= a <= t)
                    self.assertEqual(gcd(a, r), 1)
                    for p in PRIMES:
                        self.assertEqual(a % p == 0, t % p == 0 and r % p != 0)
                    self.assertEqual(keep(t, rough(r, row)), keep(a, row))

    def test_least_failure_outside_endpoint_square(self):
        # y² = x³ - x + 1. Search by magnitude, including nondivisors of t.
        base = layers(CURVE)[0]
        for r, n, m, t, full, largest, first, losses in (
            (11, 13, 5, 455, -38, 33, -38, {5: -18, 7: -28, 13: -5}),
            (55, 33, 6, 1729, -186, 180, -210, {7: -108, 13: -105, 19: -30}),
        ):
            row = rough(r, base[:n+1])
            self.assertEqual(total(row)[n], full)
            self.assertGreater(m * abs(full), n*n)
            self.assertGreater(t, n*n)
            earlier = [total(keep(s, row))[n] for s in range(1, t)]
            self.assertEqual(max(map(abs, earlier)), largest)
            self.assertLessEqual(m * largest, n*n)
            part = keep(t, row)
            self.assertEqual(total(part)[n], first)
            self.assertGreater(m * abs(first), n*n)
            self.assertEqual(gcd(t, r), 1)
            self.assertEqual([p for p in PRIMES if t % p == 0], list(losses))
            for p, loss in losses.items():
                self.assertNotEqual((t//p) % p, 0)
                self.assertEqual(first - earlier[t//p-1], loss)
                self.assertEqual(sum((n+1-j)*part[j] for j in range(p, n+1, p)), loss)
                self.assertGreater(first * loss, 0)

    def test_square_correction_and_shared_index(self):
        row = rough(77, layers(CURVE)[0])
        part = keep(5**2 * 7 * 13, row)
        self.assertEqual(part, keep(65, row))
        sums = total(part)
        left, right = total(keep(5, row)), total(keep(13, row))
        stride, twice = tuple(spaced(sums, 5)), tuple(spaced(sums, 25))
        for n in range(1, END+1):
            lost = sums[n] - right[n]
            self.assertEqual(lost, part[5]*stride[n] - 5*twice[n])
            shared = sum((n+1-d)*part[d] for d in range(65, n+1, 65))
            self.assertEqual(sums[n] - left[n] - right[n] + n, shared)
        self.assertEqual((twice[24], twice[25]), (0, 1))
        self.assertEqual((part[25], part[65], sums[65]), (-1, 10, -353))
        self.assertEqual((sums[65] - right[65], part[5]*stride[65]), (-153, 52))

    @staticmethod
    def components(row):
        # Direct spacing and cofactor scans. No middle term is obtained
        # by subtracting the other entries from the index total.
        n = len(row) - 1
        weights = [0]*(n+1)
        for u in range(1, n+1):
            weights[u] = u - sum(weights[d]*row[u//d] for d in range(1,u) if u%d == 0)
        middle = sum((n+1-d*j)*weights[d]*row[j] for d in range(2,n)
                     for j in range(1,1+n//d))
        return total(row)[n], middle, weights

    def test_shared_weight_for_all_divisors(self):
        for row in layers(CURVE):
            for n in (2, 3, 7, 25, 35, 55, 72, 121):
                for r in (1, 6, 23):
                    if gcd(n,r) != 1:
                        continue
                    for base in (row[:n+1],rough(r, row[:n+1])):
                        x,s,w = self.components(base)
                        for t in (n,n*n,n*17):
                            u,y,v = self.components(keep(t, base))
                            self.assertEqual([w[d] for d in range(1,n+1) if n%d == 0],
                                             [v[d] for d in range(1,n+1) if n%d == 0])
                            self.assertEqual(x-u, y-s)
                            self.assertEqual(x+s+w[n], total(range(n+1))[n])

    def test_two_adjacent_weights_at_55(self):
        n, m, r = 55, 8, 6*23**2
        base, next_row = (row[:n+1] for row in layers(CURVE)[:2])
        self.assertEqual(gcd(n,r),1)
        self.assertEqual(base,rough(r, base))
        x,s,w = self.components(base)
        u,y,v = self.components(keep(n,base))
        _,_,other = self.components(next_row)
        self.assertEqual((w[n],v[n],other[n]),(63,63,48))
        for weight in (w[n],other[n]):
            self.assertLessEqual(m,weight)
            self.assertLessEqual(m*weight,n*n)
        gap = sum(other[d] for d in range(1,n) if n%d == 0)
        self.assertEqual(w[n]-other[n],gap)
        self.assertEqual(gap,15)
        self.assertGreaterEqual(gap,m+1)
        self.assertEqual((x,s,u,y),(-468,29665,8,29189))
        self.assertEqual(x-u,y-s)
        self.assertEqual(x+s+8,29205)
        self.assertLessEqual(x+s+m,total(range(n+1))[n])
        supported = [total(keep(t,base))[n] for t in range(1,n+1)]
        self.assertEqual(max(map(abs,supported)),211)
        self.assertTrue(all(m*abs(t)<=n*n for t in supported))
        self.assertEqual([t for t in range(1,n+1) if t%5==0 and t%11==0],[n])
        for value in (x,x+w[n],y-s):
            self.assertGreater(m*abs(value),n*n)

    def test_first_multiple_has_fixed_sign(self):
        n, m, t = 55, 8, 5*13*29
        base = layers(CURVE)[0][:n+1]
        for a in range(1,t):
            self.assertLessEqual(m*abs(total(keep(a,base))[n]),n*n)
        x = total(keep(t,base))[n]
        self.assertEqual(x,-482)
        self.assertGreater(-m*x,n*n)
        for p in (5,13,29):
            change = x-total(keep(t//p,base))[n]
            self.assertGreater(-m*change,0)
            if n < p*p:
                y = sum((n+1-p*d)*u for d,u in enumerate(keep(t,base)) if d and p*d<=n)
                self.assertEqual(base[p]*y,change)
                self.assertNotEqual(base[p],0)
                if n < 2*p:
                    self.assertEqual((p,y,change),(29,27,-189))
                    self.assertEqual(p-base[p],36)

    def test_threshold_includes_equality(self):
        row = keep(35, rough(11, layers(CURVE)[0]))
        self.assertEqual(7 * abs(total(row)[28]), 28**2)
        self.assertGreater(8 * abs(total(row)[28]), 28**2)

        # Exact boundary in bzc_end with s=1, j=2, k=2 and m=2.
        m, c, t = 2, 16, 4096
        start = (m**2)**3
        self.assertEqual(c**3, t)
        self.assertEqual(t, start**2)
        part = keep(t, rough(55, layers(CURVE)[2]))
        sums = total(part)
        self.assertEqual(sums[start], 1051)
        for n, x in enumerate(accumulate(part)):
            self.assertLessEqual(x*x, c*n)
            if n >= start:
                self.assertLessEqual(m * abs(sums[n]), n*n)


if __name__ == "__main__":
    unittest.main()
