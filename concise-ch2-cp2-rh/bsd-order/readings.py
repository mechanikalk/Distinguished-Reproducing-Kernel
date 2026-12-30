"""Finite integer and rational checks for repeated readings, outside Lean."""

from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
import unittest


coefficients = run_path(str(Path(__file__).resolve().parents[1] /
                            "bsd-directions" / "check_217.py"))["coefficients"]

# Numerators of M_j(10000) / 10000² in increasing order of j.
SAMPLES = {
    1: (-54024, 35044110, 332695284, 1768288748, 6928366476),
    2: (424504, -79382, 96936692, 843069120, 4162158880),
    37: (8593776, 5266919, 3088217, 434892780, 3046435626),
    217: (-3502288, -47315305, 40075722, 1105317035, 5827017395),
}


def divisors(n):
    for m in range(1, isqrt(n) + 1):
        if n % m == 0:
            yield m
            if m * m != n:
                yield n // m


@lru_cache(None)
def layers(d, limit=10000):
    """Keep index zero blank. Apply the omissions only to the original row."""
    rows = [tuple(coefficients(limit, d))]
    for _ in range(4):
        new = [0] * (limit + 1)
        for m, value in enumerate(rows[-1][1:], 1):
            for n in range(m, limit + 1, m):
                new[n] += value
        rows.append(tuple(new))
    return tuple(rows)


def moments(row):
    return tuple(accumulate(accumulate(row)))


def difference(row):
    return (0,) + tuple(b - a for a, b in zip(row, row[1:]))


def undo_divisors(row):
    """Once the earlier proper divisors are removed, the diagonal has weight one."""
    recovered = list(row)
    for m in range(1, len(row)):
        for n in range(2 * m, len(row), m):
            recovered[n] -= recovered[m]
    return tuple(recovered)


def exchange_class(position, companion):
    """Use a positive representative modulo −3, or remove the factor 3 on the original."""
    value = Fraction(position)
    if companion and value < 0:
        value *= -3
    if value <= 0:
        raise ValueError("A live position is required")
    n = value.numerator * value.denominator
    for r in range(2, isqrt(n) + 1):
        while n % (r*r) == 0:
            n //= r*r
    return n // 3 if not companion and n % 3 == 0 else n


def local_classes(d, companion):
    """Test the squarefree divisor candidates against primitive pairs modulo prime powers."""
    a, b = (6*d, -3*d*d) if companion else (-3*d, 3*d*d)
    candidates = {s*g for g in divisors(3*d) for s in ((1, -1) if companion else (1,))}
    for p, modulus in ((2, 16), (3, 9), (7, 49)):
        squares = {i*i % modulus for i in range(modulus)}
        candidates = {
            g for g in candidates
            if any((g*u**4 + a*u*u*v*v + (b//g)*v**4) % modulus in squares
                   for u in range(modulus) for v in range(modulus) if u % p or v % p)
        }
    return {exchange_class(g, companion) for g in candidates}


class Readings(unittest.TestCase):
    def test_divisor_and_multiple_reads(self):
        for d in SAMPLES:
            with self.subTest(d=d):
                rows = layers(d)
                self.assertEqual(rows[0][1], 1)
                self.assertTrue(all(value == 0 for n, value in enumerate(rows[0])
                                    if gcd(n, 6*d) > 1))
                self.assertEqual(rows[1][2], 1)
                for prev, row in zip(rows, rows[1:]):
                    direct = tuple(sum(prev[m] for m in divisors(n)) for n in range(len(row)))
                    self.assertEqual(row, direct)

    def test_weights_and_adjacent_sums(self):
        for d, expected in SAMPLES.items():
            for j, row in enumerate(layers(d)):
                with self.subTest(d=d, j=j):
                    sums = moments(row)
                    for n in (*range(65), 100, 500, 1000, 2000, 5000, 10000):
                        direct = sum((n + 1 - i)*row[i] for i in range(1, n + 1))
                        self.assertEqual(sums[n], direct)
                    self.assertEqual(sums[-1], expected[j])

    def test_recover_every_layer(self):
        for d in SAMPLES:
            with self.subTest(d=d):
                rows = layers(d)
                recovered = difference(difference(moments(rows[-1])))
                self.assertEqual(recovered, rows[-1])
                for earlier in reversed(rows[:-1]):
                    recovered = undo_divisors(recovered)
                    self.assertEqual(recovered, earlier)

    def test_finite_prefix_limits(self):
        # The first 30 readings coincide on two different pairs of class spans.
        for left, right in zip(layers(2), layers(37)):
            a, b = moments(left), moments(right)
            self.assertEqual(a[:31], b[:31])
            self.assertEqual(a[31] - b[31], -8)
        # A zero can be isolated, and a sign can change after a long prefix.
        first = moments(layers(2)[1])
        self.assertGreater(first[49], 0)
        self.assertEqual(first[50], 0)
        self.assertLess(first[51], 0)
        second = moments(layers(37)[2])
        self.assertEqual((second[1000], second[2000], second[10000]),
                         (38134, -192030, 3088217))

    def test_distinct_attained_classes(self):
        # Coordinates are (R,Y) on the original and (V,B) on the companion.
        # At 217 the last point is the third intersection of the first two.
        points = {
            1: ([(1, 1)], []),
            2: ([(3, 3), (4, 4)], [(-2, 8)]),
            37: ([(Fraction(37, 4), Fraction(37**2, 8))],
                 [(Fraction(-111, 4), Fraction(3*37**2, 8))]),
            217: ([(175, 3185), (1519, 47089), (Fraction(217, 9), Fraction(-47089, 27))], []),
        }
        expected = {1: ({1}, {1}), 2: ({1}, {1, 6}),
                    37: ({1, 37}, {1, 37}), 217: ({1, 7, 31, 217}, {1})}
        for d, sides in points.items():
            for companion, witnesses in enumerate(sides):
                with self.subTest(d=d, companion=companion):
                    a, b = (6*d, -3*d*d) if companion else (-3*d, 3*d*d)
                    attained = {1}  # Include the covered class.
                    for t, y in witnesses:
                        self.assertEqual(y*y, t*(t*t + a*t + b))
                        label = exchange_class(t, companion)
                        self.assertEqual(exchange_class(Fraction(b, t), companion), label)
                        attained.add(label)
                    self.assertEqual(attained, expected[d][companion])
                    self.assertEqual(attained, local_classes(d, companion))

    def test_signs_after_recovery(self):
        # Both copies of the class 37 change the same sign. The two
        # original generators at 217 change different signs.
        for d, g, primes, signs in ((2, 6, (13, 7), (-1, -1)),
                                    (37, 37, (13,), (-1,)),
                                    (217, 7, (97, 37), (-1, 1)),
                                    (217, 31, (97, 37), (1, -1)),
                                    (217, 217, (97, 37), (-1, -1))):
            with self.subTest(d=d, g=g):
                pair = []
                for scale in (d, d*g):
                    row = difference(difference(moments(layers(scale, max(primes))[-1])))
                    for _ in range(4):
                        row = undo_divisors(row)
                    pair.append(row)
                for p, sign in zip(primes, signs):
                    self.assertNotEqual(pair[0][p], 0)
                    self.assertEqual(pair[1][p], sign * pair[0][p])
