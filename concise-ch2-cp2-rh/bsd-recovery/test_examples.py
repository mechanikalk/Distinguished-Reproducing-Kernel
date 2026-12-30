"""Finite integer and rational checks for cutting the signed double totals."""

from fractions import Fraction
from itertools import accumulate
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path
import unittest


ROOT = Path(__file__).resolve().parents[1]
read = run_path(str(ROOT / "bsd-intersections/readings.py"))
full, totals, layers = read["full"], read["totals"], read["layers"]
LIMIT = read["LIMIT"]
CUTS = (0, 1, 2, 7, 16, 39, 127, 255, 499, LIMIT-2)


def rows():
    for curve in read["CURVES"]:
        for depth in read["DEPTHS"]:
            yield layers(*curve)[depth]


def difference(values):
    """The value before the first positive endpoint is zero."""
    return (0,) + tuple(y-x for x, y in zip(values, values[1:]))


def split(row, r):
    """Recover the cut input by two differences, then subtract it."""
    cut = totals(row)[:r+1] + (0,)*(len(row)-1-r)
    head = difference(difference(cut))
    return head, tuple(x-y for x, y in zip(row, head))


def reciprocal(row):
    return tuple(accumulate((Fraction(x, i) for i, x in enumerate(row[1:], 1)),
                            initial=Fraction(0)))


def triple(i):
    return i*(i+1)*(i+2)


def mass(values):
    return tuple(accumulate((Fraction(x, triple(i))
                             for i, x in enumerate(values[1:], 1)), initial=Fraction(0)))


def triangle(n, d):
    """Double total of the ones at multiples of d."""
    q = n//d
    return q*(n+1) - d*q*(q+1)//2


def spaced(row, n, a):
    """Directly stretch the input, independent of interpolation."""
    return sum((n+1-i*a)*row[i] for i in range(1, n//a+1))


class Recovery(unittest.TestCase):
    def test_cut_tail_and_first_visible_endpoint(self):
        for row in rows():
            original = totals(row)
            passed = totals(full(row))
            for r in CUTS:
                head, tail = split(row, r)
                self.assertEqual(totals(head), original[:r+1] + (0,)*(LIMIT-r))
                self.assertEqual(totals(tail), (0,)*(r+1) + original[r+1:])
                self.assertEqual(head[:r+1], row[:r+1])
                self.assertEqual(head[r+1], original[max(r-1, 0)]-2*original[r])
                self.assertEqual(head[r+2], original[r])
                self.assertFalse(any(head[r+3:]))
                left, right = totals(full(head)), totals(full(tail))
                self.assertEqual(tuple(x+y for x, y in zip(left, right)), passed)
                self.assertFalse(any(right[:r+1]))
                self.assertEqual(right[r+1], original[r+1])
                # Spacing two first enters at twice the first possible input.
                n = 2*(r+1)
                self.assertEqual(right[r+1:n], original[r+1:n])
                if n <= LIMIT:
                    self.assertEqual(right[n], original[n]+original[r+1])

    def test_mass_and_reciprocal_prefixes(self):
        # Check the rational identities first, then clear both scans
        # independently using two permitted multiples at each endpoint.
        end = 96
        clearing = tuple(accumulate((triple(i) for i in range(1, end+1)), lcm, initial=1))
        for row in rows():
            row = row[:end+1]
            original, prefixes = totals(row), reciprocal(row)
            source = mass(original)
            for r in (0, 1, 2, 7, 16, 39, 64, end-2):
                head, tail = split(row, r)
                h, t = totals(head), totals(tail)
                mh, mt = mass(h), mass(t)
                ph, pt = reciprocal(head), reciprocal(tail)
                ah = tuple(accumulate(ph))
                for d in range(end+1):
                    self.assertEqual(mh[d], source[min(d, r)])
                    self.assertEqual(mh[d]+mt[d], source[d])
                    self.assertEqual(ph[d]+pt[d], prefixes[d])
                    self.assertEqual((d+2)*ah[d], 2*(d+2)*(d+1)*mh[d]+h[d])
                    if d >= r+2:
                        self.assertEqual(ph[d], 2*source[r])
                        self.assertEqual(pt[d], prefixes[d]-2*source[r])
                        self.assertEqual(sum(head[:d+1]), 0)
                # At r+1 the boundary correction still enters the prefix.
                self.assertEqual(ph[r+1], 2*source[r]-Fraction(original[r], r+2))
                for d in (r+2, end):
                    for scale in (clearing[d], 5*clearing[d]):
                        weighted = sum((scale//triple(i))*original[i] for i in range(1, r+1))
                        sliced = sum((scale//i)*head[i] for i in range(1, d+1))
                        self.assertEqual(weighted, scale*source[r])
                        self.assertEqual(sliced, 2*weighted)

    def test_head_weighted_divisor_total(self):
        for row in rows():
            row = row[:97]
            source = mass(totals(row))
            for r in (0, 1, 5, 23, 61):
                head, _ = split(row, r)
                prefix = reciprocal(head)
                passed = totals(full(head))
                for n, actual in enumerate(passed):
                    # Abel weights telescope from d T_d to (d+1) T_{d+1}.
                    weights = [d*triangle(n, d) for d in range(1, n+2)]
                    gaps = [x-y for x, y in zip(weights, weights[1:])]
                    self.assertTrue(all(g >= 0 for g in gaps))
                    self.assertEqual(sum(gaps), n*(n+1)//2)
                    early = sum(g*prefix[d] for d, g in enumerate(gaps[:r+1], 1))
                    late = 2*source[r]*(r+2)*triangle(n, r+2)
                    self.assertEqual(early+late, actual)

    def test_spacing_support(self):
        signs = set()
        for row in rows():
            for r in (0, 1, 4, 17, 59, 200):
                _, tail = split(row, r)
                values, passed = totals(tail), totals(full(tail))
                for n in (*range(40), r, r+1, 2*r+1, 2*r+2, 3*r+5, LIMIT):
                    total = 0
                    for a in range(1, n+3):
                        q, h = divmod(n, a)
                        term = spaced(tail, n, a)
                        self.assertEqual(term, (a-1-h)*values[max(q-1, 0)]+(h+1)*values[q])
                        if n < a*(r+1):
                            self.assertEqual(term, 0)
                        if n == a*(r+1):
                            self.assertEqual(term, values[r+1])
                        signs.add((term > 0)-(term < 0))
                        total += term
                    self.assertEqual(total, passed[n])
        self.assertEqual(signs, {-1, 0, 1})

    def check_power(self, row, k, m, c, r):
        original = totals(row)
        self.assertLessEqual(k**k*c, r)
        for i in range(r+1, len(row)):
            self.assertLessEqual(abs(m*original[i])**k, c*i**(2*k-1))
        _, tail = split(row, r)
        values = totals(tail)
        signs = set()
        for n, actual in enumerate(totals(full(tail))):
            signed = cap = 0
            # Ignore exactly those spacings with r a > n, as in brv_scan.
            hits = n//r if r else n
            self.assertLessEqual(r*hits, n)
            budget = c*n**(2*k-1)
            for a in range(1, hits+1):
                q, h = divmod(n, a)
                left, right = values[q-1], values[q]
                cost = a*max(abs(m*left), abs(m*right))
                self.assertLessEqual(a**(k-1)*cost**k, budget)
                signed += m*((a-1-h)*left + (h+1)*right)
                cap += cost
                self.assertLessEqual(abs(signed), cap)
                self.assertLessEqual(cap**k, a*k**k*budget)
            self.assertEqual(signed, m*actual)
            self.assertLessEqual(abs(m*actual), n*n)
            signs.add((actual > 0)-(actual < 0))
        return signs

    def test_power_uniform_across_finite_cuts(self):
        # Fixed budgets for actual coefficient rows through LIMIT. A single
        # budget is tested at several later cuts and at every endpoint.
        cases = (
            # curve, depth, k, m, c, first r
            ((-7, 10), 2, 1, 2, 54, 54),
            ((-1, 0), 0, 2, 1, 1, 4),
            ((0, 8), 1, 2, 1, 2, 8),
            ((-1, 0), 0, 2, 5, 5, 32),
            ((-7, 10), 2, 2, 5, 27, 128),
            ((0, 8), 0, 3, 1, 1, 27),
            ((-1, 1), 1, 3, 4, 3, 99),
            ((0, 8), 0, 4, 1, 1, 256),
        )
        signs = set()
        for curve, depth, k, m, c, start in cases:
            for r in (start, start+1, 2*start, LIMIT-1):
                with self.subTest(curve=curve, depth=depth, k=k, m=m, r=r):
                    signs.update(self.check_power(layers(*curve)[depth], k, m, c, r))
        self.assertEqual(signs, {-1, 0, 1})

    def test_mass_separates_one_strict_endpoint(self):
        # Changing three adjacent coefficients can change just one double
        # total. This attains the lower bound despite mixed signs.
        row = layers(-7, 10)[2]
        original = totals(row)
        left = mass(original)
        for d in (1, 2, 5, 97, LIMIT-2):
            changed = list(row)
            for k, jump in enumerate((1, -2, 1)):
                changed[d+k] += jump
            higher = totals(changed)
            right = mass(higher)
            for n, (u, v) in enumerate(zip(left, right)):
                self.assertEqual(higher[n]-original[n], int(n == d))
                self.assertEqual((v-u)*triple(d), int(n >= d))

    def test_odd_slice_and_aligned_difference(self):
        # Direct scans from the original coefficient recurrence. No
        # success at an infinite depth is inferred from these witnesses.
        row = layers(-7, 10)[2]
        odd = totals(x if n % 2 else 0 for n, x in enumerate(row))
        twice = totals(x if n % 4 == 2 else 0 for n, x in enumerate(row))
        gap = totals(x-row[n//2] if n % 8 == 4 else 0 for n, x in enumerate(row))
        for target, readings in ((twice, ((25, -103, 32), (19, -31, 28),
                                           (15, -2, 32), (6, 10, 14), (2, 2, 2))),
                                 (gap, ((28, -116, 38), (20, -40, 33),
                                        (15, -2, 20), (12, 8, 11), (7, 8, 4)))):
            self.assertEqual((odd[1], target[1]), (1, 0))
            for a, expected in zip((-3, -1, 0, 1, 3), readings):
                first = next((i, u, v) for i, (u, v) in enumerate(zip(odd, target))
                             if u < a*v)
                self.assertEqual(first, expected)

    def test_proper_scan_reversal_and_stopped_multiplicity(self):
        expected = {
            (0, 8): (145, -2, 2837, -2839),
            (-7, 10): (32, -5, 203, -208),
            (-1, 1): (124, -3, 2157, -2160),
        }
        proper = read["proper"]
        weights = proper((0,)+(1,)*LIMIT)
        stop = proper(weights)
        keep = tuple(w if not s else 0 for w, s in zip(weights, stop))
        kept = totals(keep)
        for curve, first in expected.items():
            row = proper(layers(*curve)[0])
            all_totals = totals(row)
            rest = totals(v-k for v, k in zip(row, keep))
            self.assertEqual(all_totals[:3], (0, 0, 1))
            self.assertEqual(all_totals, tuple(x+y for x, y in zip(kept, rest)))
            self.assertEqual(next((i, v, kept[i], rest[i]) for i, v in
                                  enumerate(all_totals) if v < 0), first)

    def test_power_boundaries(self):
        # A large early term may violate the power bound before the cut.
        # At later squares the quadratic-power hypothesis is attained.
        values = (0, 1000000, 0, 0, 0) + tuple(
            (-1)**i*isqrt(i**3) for i in range(5, 129))
        self.assertEqual(values[9]**2, 9**3)
        row = difference(difference(values))
        self.assertEqual(self.check_power(row, 2, 1, 1, 4), {-1, 0, 1})
        self.assertEqual(self.check_power((0,)*17, 3, 7, 0, 0), {0})
        self.assertEqual(self.check_power((0, 1, -2, 1, 0, 0), 2, 5, 0, 1), {0})


if __name__ == "__main__":
    unittest.main()
