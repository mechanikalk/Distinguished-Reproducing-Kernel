"""Finite checks of stopped divisor scans and a reversible chord."""

from fractions import Fraction
from functools import lru_cache
from math import factorial, prod
from pathlib import Path
from runpy import run_path
import unittest


HERE = Path(__file__).resolve().parent
examples = HERE.parent / "bsd-intersections"
read = run_path(str(examples / "readings.py"))
corners = run_path(str(examples / "corners.py"))
third = corners["third"]
proper, totals, difference = read["proper"], read["totals"], read["difference"]
LIMIT = read["LIMIT"]


def multiplicity(n):
    """Factor n independently of the divisor scans and count prime orderings."""
    exponents = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            exponents.append(e)
        p += 1
    if n > 1:
        exponents.append(1)
    s = sum(exponents)
    return s, factorial(s) // prod(map(factorial, exponents))


def split(source, last):
    """The next scan of ones decides the split even when signed terms cancel."""
    counts = (0,) + (1,)*LIMIT
    row = source
    for s in range(last+1):
        more = proper(counts)
        kept = tuple(0 if more[n] else x for n, x in enumerate(row))
        rest = tuple(x-k for x, k in zip(row, kept))
        yield s, counts, more, kept, rest
        counts, row = more, proper(row)


def weighted(row, end):
    return sum((end+1-n)*row[n] for n in range(1, end+1))


@lru_cache(None)
def direct_count(a, b, p):
    return 1 + sum((y*y-x**3-a*x-b) % p == 0 for x in range(p) for y in range(p))


class Saturation(unittest.TestCase):
    def test_stop_and_multiplicity(self):
        factors = [multiplicity(n) for n in range(1, LIMIT+1)]
        # Include zero passes, the unit, repeated prime powers and a pass
        # beyond the longest chain in the finite sample.
        source = read["layers"](-7, 10)[0]
        for s, counts, more, kept, rest in split(source, LIMIT.bit_length()):
            for n, (omega, ways) in enumerate(factors, 1):
                self.assertEqual(more[n] == 0, omega <= s, (s, n))
                self.assertEqual(kept[n], ways if omega == s else 0, (s, n))
                if omega <= s:
                    self.assertEqual((counts[n], rest[n]), (kept[n], 0), (s, n))
                    self.assertLessEqual(counts[n], (s+1)**s)

    def test_signed_remainder_and_totals(self):
        rows = read["layers"](0, 8)
        sums = tuple(map(totals, rows))
        for depth in read["DEPTHS"]:
            for s, _, more, kept, rest in split(rows[depth], max(read["ORDERS"])):
                signed = difference(rows, depth, s)
                self.assertEqual(rest, tuple(x if more[n] else 0 for n, x in enumerate(signed)))
                target = difference(sums, depth, s)
                left, right = totals(kept), totals(rest)
                self.assertEqual(tuple(x+y for x, y in zip(left, right)), target)
                for end in (0, 2**s-1, 2**s, 145, 210, LIMIT):
                    self.assertEqual((left[end], right[end]),
                                     (weighted(kept, end), weighted(rest, end)))
                if depth == 0 and s == 1:
                    self.assertEqual((left[145], right[145], target[145]), (2837, -2839, -2))

    def test_retained_jump_at_cube_size(self):
        for a, b in read["CURVES"]:
            base = read["layers"](a, b)[0]
            for s, _, more, _, rest in split(base, LIMIT.bit_length()):
                prefix = totals(rest)
                later = proper(more)
                for p in read["PRIMES"][1:]:
                    n = p * 2**s
                    if n > LIMIT:
                        break
                    self.assertTrue(more[n])
                    self.assertFalse(later[n])
                    jump = prefix[n] - 2 * prefix[n-1] + prefix[n-2]
                    self.assertEqual(jump, base[p] + s**2, (a, b, s, p))
                    if p <= 101 and read["general"]["omitted"](a, b) % p:
                        count = direct_count(a, b, p)
                        self.assertEqual(jump + count, p + 1 + s**2)

    def test_full_depth_subtraction(self):
        for a, b in read["CURVES"]:
            rows = read["layers"](a, b)
            for s, _, more, kept, rest in split(rows[0], max(read["ORDERS"])):
                reduced = tuple(x-y for x, y in zip(rows[s], kept))
                self.assertEqual(totals(rows[s]),
                                 tuple(x+y for x, y in zip(totals(reduced), totals(kept))))
                if s:
                    # The original layer still includes its lower differences.
                    self.assertEqual((reduced[1], rest[1], more[1]), (1, 0, 0))

    def test_same_cube_at_61(self):
        points = [(Fraction(-7, 4), Fraction(13, 8))]
        for _ in range(3):
            points.append(third(0, 8, points[-1], points[-1]))
        marks = tuple(corners["stages"](0, 8, reversed(points)))[-1]
        left, size, label, _ = corners["grid"](0, 8, marks, 61)
        self.assertEqual((left, size, label), (60, 76, -14))
        order, _, more, kept, rest = list(split(read["layers"](0, 8)[0], 4))[-1]
        t = 1 + len(marks)
        n = t * 61
        self.assertEqual((order, t, n, kept[t], rest[t]), (4, 16, 976, 1, 0))
        self.assertTrue(more[n])
        prefix = totals(rest)
        jump = prefix[n] - 2*prefix[n-1] + prefix[n-2]
        self.assertEqual(prefix[n-2:n+1], (3607241, 3617382, 3627525))
        self.assertEqual((kept[n], jump), (0, 2))
        self.assertEqual(left + t + jump, 62 + order**2)

    def test_common_position_across_layers(self):
        def dyadic_part(point):
            d = point[0].denominator
            return d & -d

        # Fix the new position before choosing any of the six old inputs.
        z = Fraction(9, 4), Fraction(19, 8)
        for _ in range(3):
            z = third(-7, 10, z, z)
        self.assertEqual(dyadic_part(z), 256)
        u = Fraction(1, 4), Fraction(23, 8)
        for layer in (4, 16, 64):
            self.assertEqual(dyadic_part(u), layer)
            for old in (u, (u[0], -u[1])):
                y = third(-7, 10, z, old)
                self.assertEqual(dyadic_part(y), layer)
                self.assertEqual(third(-7, 10, y, old), z)
            u = third(-7, 10, u, u)

    def test_pivot_chord(self):
        # This checks the layer change and reverse chord only. A finite
        # calculation cannot certify freedom over an entire prior family.
        u = Fraction(9, 4), Fraction(19, 8)
        x = Fraction(1, 4), Fraction(23, 8)
        z = third(-7, 10, x, u)
        self.assertEqual(z, (Fraction(-39, 16), Fraction(227, 64)))
        self.assertEqual(third(-7, 10, z, u), x)
        # An integer can clear k*x to an odd integer iff its reduced
        # numerator is odd.
        def layers(point):
            return tuple((k*point[0]).numerator % 2 for k in (4, 8))

        self.assertEqual((layers(u), layers(x), layers(z)), ((1, 0), (1, 0), (1, 1)))


if __name__ == "__main__":
    unittest.main()
