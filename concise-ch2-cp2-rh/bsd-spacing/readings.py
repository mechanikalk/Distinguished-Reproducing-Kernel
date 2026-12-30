"""Exact finite checks of signed prefixes and spacing gaps. No tail limit is tested."""

from fractions import Fraction
from itertools import accumulate
from math import comb, lcm, prod
from pathlib import Path
from runpy import run_path
import unittest


block = run_path(str(Path(__file__).resolve().parents[1] / "bsd-block" / "readings.py"))
curve, omit, divisors, total, spaced = (
    block[name] for name in ("curve", "omit", "divisors", "total", "spaced"))
stride = block["omission"]["stride"]
LIMIT = block["LIMIT"]
COMMON = lcm(*range(1, LIMIT+1))
ENDPOINTS = (*range(129), 169, 217, 288, 361, 625, 695, 961, 974, 997, LIMIT)


def triangle(n, d):
    q = n//d
    return q*(n+1) - d*q*(q+1)//2


def gap(n, d):
    return d*triangle(n, d) - (d+1)*triangle(n, d+1)


def prefixes(f, multiple):
    return [0] + list(accumulate((multiple//d)*f[d] for d in range(1, len(f))))


def first_negative(f):
    return next((d for d, s in enumerate(prefixes(f, COMMON)) if s < 0), None)


def difference(f, p):
    return [x-y for x, y in zip(f, stride(f, p))]


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.samples = {}
        for model in block["omission"]["MODELS"]:
            f = list(curve["coefficients"](*model))
            rows = [f]
            for _ in range(5):
                rows.append(divisors(rows[-1]))
            cls.samples[model] = rows

    def test_gaps(self):
        ones = total([0]+[1]*LIMIT)
        for n in range(LIMIT+1):
            drops = [gap(n, d) for d in range(1, n+3)]
            self.assertGreaterEqual(min(drops), 0)
            self.assertEqual(max(drops), n)
            self.assertEqual(drops[-2:], [0, 0])
            self.assertEqual(sum(drops), n*(n+1)//2)
            if n:
                self.assertEqual(drops[n-1], n)
            for d in range(1, n+1):
                # A full shift by d leaves a remainder correction at d+1.
                self.assertEqual(drops[d-1]-gap(n-d, d), d-(n+1) % (d+1))
        for n in ENDPOINTS:
            for d in range(1, n+3):
                hits = sum(n+1-i for i in range(d, n+1, d))
                self.assertEqual(triangle(n, d), hits)
                self.assertEqual(spaced(ones, d, n), hits)
                if d <= n:
                    self.assertEqual(hits-triangle(n-d, d), n-d+1)
                    self.assertEqual(hits-triangle(n-1, d), n//d)

    def test_signed_mix(self):
        for model, rows in self.samples.items():
            for j, row in enumerate(rows):
                for mask in (1, 13*37*61):
                    f = omit(row, mask)
                    values = total(divisors(f))
                    with self.subTest(model=model, depth=j, mask=mask):
                        for n in ENDPOINTS:
                            multiple = lcm(*range(1, n+1))*(1 if n % 2 else 7)
                            prefix = prefixes(f[:n+1], multiple)
                            mass = mix = plain = 0
                            for d in range(1, n+1):
                                drop = gap(n, d)
                                mass += drop
                                mix += drop*prefix[d]
                                plain += f[d]*triangle(n, d)
                                # The next scaled weight accounts for the open end.
                                tail = (d+1)*triangle(n, d+1)
                                self.assertEqual(mass+tail, triangle(n, 1))
                                self.assertEqual(mix+tail*prefix[d], multiple*plain)
                            self.assertEqual(mass, n*(n+1)//2)
                            self.assertEqual(mix, multiple*values[n])
                            if n:
                                self.assertLessEqual(min(prefix[1:])*mass, mix)
                                self.assertGreaterEqual(max(prefix[1:])*mass, mix)

    def test_signed_thresholds(self):
        for rows in self.samples.values():
            for row in rows:
                for mask in (1, 210, 13*37*61):
                    f = omit(row, mask)
                    lows = prefixes(f, COMMON)
                    least = COMMON
                    for n, v in enumerate(total(divisors(f))[1:], 1):
                        least = min(least, lows[n])
                        if v < 0:
                            self.assertLess(least, 0)
                        for k in (1, 2, 4, 16, 100):
                            if 2*k*v <= n*n:
                                self.assertLess(k*least, COMMON)
        # One signed drop need not be small in absolute value.
        self.assertEqual(prefixes([0, 1, -8], 2), [0, 2, -6])

    def test_prime_difference(self):
        for model, rows in self.samples.items():
            for j, f in enumerate(rows):
                for p in (2, 3, 5, 7, 13, 23, 31, 37, 61, 997):
                    kept = omit(f, p)
                    passed = divisors(kept)
                    with self.subTest(model=model, depth=j, p=p):
                        self.assertEqual(omit(divisors(f), p), difference(passed, p))
                        self.assertEqual(divisors(difference(f, p)), difference(divisors(f), p))
                        self.assertEqual(omit(kept, p), kept)
                        if j == 0 and curve["omitted"](*model) % p == 0:
                            self.assertEqual(f, kept)
                            self.assertEqual((passed[p], difference(passed, p)[p]), (1, 0))

    def test_finite_exclusion(self):
        for model, rows in self.samples.items():
            for factors in ((2,), (2, 3, 5, 7), (13, 37, 61)):
                mask = prod(factors)
                altered = omit(rows[0], mask)
                for j, f in enumerate(rows):
                    with self.subTest(model=model, depth=j, mask=mask):
                        rough = omit(f, mask)
                        self.assertEqual(rough, omit(f, mask**2))
                        shifted = altered
                        for p in reversed(factors):
                            for _ in range(j):
                                shifted = difference(shifted, p)
                        self.assertEqual(shifted, rough)
                        if j:
                            for p in factors:
                                self.assertEqual((rough[p], altered[p]), (0, j))
                    altered = divisors(altered)

    def test_factorization(self):
        # Local powers are derived from the point count, then repeated
        # divisor sums add the binomial multiplicities at each exponent.
        for model, rows in self.samples.items():
            h = curve["omitted"](*model)
            local = [{} for _ in rows]
            for p in curve["PRIMES"]:
                a = p+1-curve["count"](*model, p)
                coeff = [1]
                power = p
                while power <= LIMIT:
                    k = len(coeff)
                    correction = p*coeff[-2] if k > 1 else 0
                    coeff.append(a*coeff[-1]-correction if h % p else 0)
                    local[0][power] = coeff[k]
                    for j in range(1, len(rows)):
                        local[j][power] = sum(comb(k-i+j-1, j-1)*c
                                              for i, c in enumerate(coeff))
                    power *= p
            for n in range(1, LIMIT+1):
                powers = []
                for p in block["FACTORS"][n]:
                    d = p
                    while n % (d*p) == 0:
                        d *= p
                    powers.append(d)
                self.assertEqual(prod(powers), n)
                for j, f in enumerate(rows):
                    self.assertEqual(f[n], prod(local[j][d] for d in powers), (model, j, n))

    def test_single_prime_across_layers(self):
        seen = 0
        for model, rows in self.samples.items():
            for i, f in enumerate(rows):
                for n in range(2, LIMIT+1):
                    if f[n] >= 0:
                        continue
                    witnesses = []
                    for p in block["FACTORS"][n]:
                        d = p
                        powers = [d]
                        while n % (d*p) == 0:
                            d *= p
                            powers.append(d)
                        if f[d] >= 0:
                            continue
                        witnesses.append(p)
                        for earlier in rows[:i+1]:
                            self.assertTrue(any(earlier[m] < 0 for m in powers),
                                            (model, n, i, p))
                    self.assertTrue(witnesses)
                    seen += 1
        self.assertGreater(seen, 0)

    def test_residual_column(self):
        # The rational mark (3,5) survives on y²=x³−2 at eleven.
        p = 11
        f = curve["coefficients"](0, -2)
        g = divisors(f)
        cells = [(x, y) for x in range(p) for y in range(p)
                 if (y*y-x**3+2) % p == 0]
        cells.remove((3, 5))
        c = len(cells)
        self.assertEqual((c, g[p], f[p], g[p*p]), (10, 1, 0, -10))
        self.assertEqual(c + g[p], p)
        self.assertEqual(f[p] + 1, g[p])
        cut = divisors(omit(f, p))
        first = stride(g, p)
        second = stride(first, p)
        for n in range(1, LIMIT+1):
            self.assertEqual(g[n]+p*second[n], cut[n]+(p-c-1)*first[n])

    def test_early_cost(self):
        # Use synthetic signed rows with exact cancellation after a cutoff.
        for c in (2, 3, 7, 11):
            f = [0, 1]+[0]*(LIMIT-1)
            f[c] = -c
            sums = prefixes(f, COMMON)
            self.assertTrue(all(s == 0 for s in sums[c:]))
            for k in (1, 2, 7, 29):
                for n, value in enumerate(total(divisors(f))[1:], 1):
                    self.assertLessEqual(2*k*abs(value), n*(n+1)//2+c*n*(2*k))
                    if n >= c*2*k:
                        self.assertLessEqual(k*abs(value), n*n)

    def test_first_negative(self):
        f, g = self.samples[0, 217**3][:2]
        # None means no negative prefix through the fixed endpoint 1000.
        for mask, expected in ((1, (127, None, None)), (210, (157, 757, None)),
                               (13*37*61, (67, 695, 974))):
            cut = omit(f, mask)
            cases = cut, omit(g, mask), divisors(cut)
            self.assertEqual(tuple(map(first_negative, cases)), expected)
            for row, end in zip(cases, expected):
                direct = list(accumulate(Fraction(x, i) for i, x in enumerate(row[1:], 1)))
                self.assertEqual(next((d for d, x in enumerate(direct, 1) if x < 0), None), end)
            # Even the observed negative prefixes at depth one do not
            # force a negative next double total by this endpoint.
            for row in cases[1:]:
                self.assertGreaterEqual(min(total(divisors(row))), 0)


if __name__ == "__main__":
    unittest.main()
