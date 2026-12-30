"""Finite checks of the two running sums and the passage to the next depth."""

from itertools import accumulate
from pathlib import Path
from runpy import run_path
import unittest


curve = run_path(str(Path(__file__).resolve().parents[1] / 'bsd-general' / 'readings.py'))


def total(f):
    return list(accumulate(accumulate(f)))


def spaced(t, m, n):
    q, r = divmod(n, m)
    return (m-r-1)*t[max(0, q-1)] + (r+1)*t[q]


def divisors(f):
    result = [0]*len(f)
    for k in range(1, len(f)):
        for n in range(k, len(f), k):
            result[n] += f[k]
    return result


class Readings(unittest.TestCase):
    def test_interpolation(self):
        for f in ([0, 1, -7, 0, 6, -11, 2, 0, 14], [0, -3, 0, 4, 11, 8, -9, -10]):
            t = total(f)
            for m in range(1, 2*len(f)):
                sparse = [f[i//m] if i % m == 0 else 0 for i in range(len(f))]
                self.assertEqual(total(sparse), [spaced(t, m, n) for n in range(len(f))])
            self.assertEqual(total(divisors(f)), [
                sum(spaced(t, m, n) for m in range(1, n+1)) for n in range(len(f))])

    def test_tail_and_signs(self):
        for a, b in [(0, 1), (0, 8), (0, 217**3), (-1, 0), (-1, 1), (2, -1)]:
            rows = list(curve['layers'](a, b))
            for f, g in zip(rows, rows[1:]):
                before, after = total(f), total(g)
                self.assertEqual(divisors(f), list(g))
                minimum = 0
                for n in range(1, 165):
                    minimum = min(minimum, before[n])
                    if minimum >= 0:
                        self.assertGreaterEqual(after[n], 0)
                    d = n//2
                    terms = [spaced(before, m, n) for m in range(1, n+1)]
                    head = sum(terms[:n-d])
                    self.assertEqual(terms[n-d:], list(range(d, 0, -1)))
                    self.assertEqual(head+d*(d+1)//2, after[n])
                    if n == 2*d and 16*abs(after[n]) <= n*n:
                        self.assertLess(16*head, -n*n)
                        self.assertLess(minimum, 0)

    def test_rank_examples(self):
        for b, neg, expected in [
            (1, (9, None), (221696, 346946)),
            (8, (9, 51), (-138472, -13222)),
            (217**3, (25, 288), (-451070, -325820)),
        ]:
            f, g, *_ = curve['layers'](0, b)
            left, right = total(f), total(g)
            self.assertEqual(tuple(next((i for i, x in enumerate(t) if x < 0), None)
                                   for t in (left, right)), neg)
            head = sum(spaced(left, m, 1000) for m in range(1, 501))
            self.assertEqual((head, right[1000]), expected)
            self.assertEqual(right[1000]-head, 125250)

    def test_signed_controls(self):
        # Only the normalized scan laws apply here. These are artificial inputs.
        for c in (0, 2, 3):
            f = [0, 1, -c] + [0]*398
            g = divisors(f)
            s, t = total(f), total(g)
            for d in range(1, 201):
                head = sum(spaced(s, m, 2*d) for m in range(1, d+1))
                self.assertEqual(t[2*d], (2-c)*d*d+d)
                self.assertEqual(head, t[2*d]-d*(d+1)//2)
                if c == 3:
                    self.assertLess(16*head, -4*d*d)
                    if d >= 2:
                        self.assertGreater(16*abs(t[2*d]), 4*d*d)
