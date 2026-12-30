"""Finite arithmetic checks on y² = x³ − x + 1 and y² = x³ + 8.

The lists are signed rational points. These checks do not assume that the
points are independent or infer an eventual bound from finitely many totals.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations, product
from pathlib import Path
from runpy import run_path
import unittest

source = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
A, B = -1, 1
PRIMES = (5, 7, 11, 13)
LIMIT = 600
P, NEG = (-1, -1), (-1, 1)
SIGNED = (P, NEG, (0, -1), (0, 1))
# Two successive tangent intersections starting at (0, 1).
T = (Fraction(1, 4), Fraction(7, 8))
U = (Fraction(-223, 784), Fraction(24655, 21952))


@lru_cache(None)
def grid(p):
    return {1 + x + p*y for x, y in product(range(p), repeat=2)
            if source["error"](A, B, x, y) % p == 0}


def cell(p, point):
    if any(v.denominator % p == 0 for v in point):
        return None
    x, y = (v.numerator * pow(v.denominator, -1, p) % p for v in point)
    return 1 + x + p*y


def scan(p, marks):
    left = grid(p) - {cell(p, point) for point in marks}
    return len(left), sum(left)


def total(row):
    return list(accumulate(accumulate(row)))


def omitted_totals(p, original):
    """Remove p-multiples before doing the divisor passes independently."""
    row = [v if n % p else 0 for n, v in enumerate(original)]
    yield total(row)
    for _ in range(4):
        nxt = [0] * len(row)
        for d in range(1, len(row)):
            for n in range(d, len(row), d):
                nxt[n] += row[d]
        row = nxt
        yield total(row)


class Examples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [row[:LIMIT+1] for row in source["layers"](A, B)]
        cls.omitted = {p: list(omitted_totals(p, cls.rows[0])) for p in PRIMES}

    def readings(self, p, k):
        row = self.rows[k]
        base = total(row)
        stride = total(row[n//p] if n % p == 0 else 0 for n in range(len(row)))
        twice = total(row[n//(p*p)] if n % (p*p) == 0 else 0 for n in range(len(row)))

        def change(marks):
            count, _ = scan(p, marks)
            marked = [x - (p-count-k)*y + p*z for x, y, z in zip(base, stride, twice)]
            return [u-v for u, v in zip(marked, self.omitted[p][k])]

        return stride, change

    def test_one_free_and_one_dependent_position(self):
        # Coordinates from BYjStart. The two freedom judgements are
        # supplied by Lean, not inferred from the arithmetic below.
        p = 5
        positions = {1 + x + p*y for x, y in product(range(p), repeat=2)
                     if source["error"](0, 8, x, y) % p == 0}
        self.assertEqual(positions, {4, 8, 12, 17, 23})
        first = (Fraction(-7, 4), Fraction(13, 8))
        second = (-2, 0)
        for x, y in [first, second]:
            self.assertEqual(source["error"](0, 8, x, y), 0)
        survivors = [positions - {cell(p, point)} for point in (first, second)]
        self.assertEqual([(len(s), sum(s)) for s in survivors], [(4, 56), (4, 60)])
        raw, once, twice, *_ = source["layers"](0, 8)
        self.assertEqual(raw[p], 0)
        omitted = list(omitted_totals(p, raw[:LIMIT+1]))
        for k, row in [(1, once), (2, twice)]:
            base = total(row)
            step = total(row[n//p] if n % p == 0 else 0 for n in range(len(row)))
            step2 = total(row[n//25] if n % 25 == 0 else 0 for n in range(len(row)))

            def reading(s, n):
                return base[n] - (p-len(s)-k)*step[n] + p*step2[n]

            a, b = survivors
            if k == 1:
                self.assertEqual([reading(s, p) for s in (positions, a, b, a & b)], [16, 15, 15, 14])
            else:
                self.assertEqual([reading(s, p) for s in (positions, a, b, a & b)], [29, 28, 28, 27])
            for n in range(1, LIMIT+1):
                self.assertEqual(reading(a, n), reading(b, n))
                self.assertEqual(reading(a if k == 1 else a & b, n), omitted[k][n])
                self.assertEqual(reading(a, n) - reading(a & b, n), step[n])

    def test_short_grid_counts_and_positions(self):
        points = SIGNED + (T, U)
        for x, y in points:
            self.assertEqual(source["error"](A, B, x, y), 0)
        for p in PRIMES + (2, 3, 23):
            self.assertEqual(1+len(grid(p)), source["count"](A, B, p))
            remaining = grid(p).copy()
            for i, point in enumerate(points, 1):
                remaining.discard(cell(p, point))
                count, position = scan(p, points[:i])
                self.assertEqual((count, position), (len(remaining), sum(remaining)))
                self.assertTrue(0 <= len(grid(p))-count <= i)
        self.assertNotEqual(scan(5, [P]), scan(5, [NEG]))
        self.assertEqual(scan(5, [P, T]), scan(5, [P]))
        self.assertEqual(scan(7, [U]), scan(7, []))

    def test_four_changes_and_first_multiple(self):
        # All these signed points occupy distinct cells at the tested primes.
        lists = [frozenset(c) for i in range(5) for c in combinations(SIGNED, i)]
        for p in PRIMES:
            self.assertTrue(source["omitted"](A, B) % p)
            for k in range(5):
                stride, change = self.readings(p, k)
                self.assertEqual(stride[p], 1)
                values = {f: change(f) for f in lists if len(f) <= k}
                empty = values[frozenset()]
                for left, right in product(values, repeat=2):
                    if len(left) + len(right) != k:
                        continue
                    q = len(left & right)
                    union = values[left | right]
                    with self.subTest(p=p, k=k, left=left, right=right):
                        self.assertEqual(empty, [a+b for a, b in zip(values[left], values[right])])
                        self.assertEqual(union, [q*y for y in stride])
                        self.assertEqual(union[p], q)
                        self.assertEqual(empty[p]-union[p] == k, q == 0)

    def test_actual_loss_at_exceptional_cells(self):
        # Each pair is rationally disjoint. A collision or missing
        # representative leaves one copy even at a retained prime.
        for p, marks, lost in [(5, (P, T), 1), (7, (P, U), 1),
                               (11, (P, U), 1), (13, (P, U), 2)]:
            self.assertEqual(len(grid(p))-scan(p, marks)[0], lost)
            stride, change = self.readings(p, 2)
            self.assertEqual(change(marks), [(2-lost)*y for y in stride])
            self.assertEqual(change([])[p]-change(marks)[p], lost)

    def test_signed_and_zero_endpoints(self):
        for p, n, expected in [(5, 4, 0), (5, 210, 2), (5, 211, -11), (13, 548, 0)]:
            stride, change = self.readings(p, 1)
            direct = sum((n+1-p*d)*self.rows[1][d] for d in range(1, n//p+1))
            self.assertEqual(direct, expected)
            self.assertEqual(stride[n], direct)
            self.assertEqual(change([])[n], direct)
            self.assertEqual(change([P])[n], 0)


if __name__ == "__main__":
    unittest.main()
