"""Finite checks of the complete residue scans, separate from Lean replay."""

from collections import Counter
from functools import lru_cache
from pathlib import Path
from runpy import run_path
import unittest


general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
ODD_PRIMES = tuple(p for p in general["PRIMES"] if 3 <= p <= 61)


@lru_cache(None)
def columns(a, p):
    """Visit each cell once and charge the unique constant making it a hit."""
    table = [[0] * p for _ in range(p)]
    for cell in range(1, p*p + 1):
        y, x = divmod(cell - 1, p)
        b = -general["error"](a, 0, x, y) % p
        table[b][x] += 1
    return tuple(tuple(row) for row in table)


def traces(a, p):
    return tuple(p - sum(row) for row in columns(a, p))


class Residues(unittest.TestCase):
    def test_difference_of_squares(self):
        for p in ODD_PRIMES:
            gap = Counter((y*y - z*z) % p for y in range(p) for z in range(p))
            self.assertEqual(gap[0], 2*p - 1)
            self.assertEqual([gap[t] for t in range(1, p)], [p - 1] * (p - 1))

    def test_three_includes_omitted_prime(self):
        # x^3 - x is zero on every residue. All nine ordered pairs agree.
        self.assertEqual(traces(-1, 3), (0, -3, 3))
        self.assertEqual(sum(t*t for t in traces(-1, 3)), 3 * (9 - 3))
        for b in range(3):
            self.assertEqual(general["omitted"](-1, b) % 3, 0)
            self.assertEqual(general["coefficients"](-1, b)[3], 0)
        self.assertEqual(traces(0, 3), (0, 0, 0))

    def test_five_singular_labels_count_toward_the_moment(self):
        p, a = 5, 2
        self.assertEqual([sum(row) for row in columns(a, p)], [1, 6, 6, 6, 6])
        signed = traces(a, p)
        self.assertEqual(signed, (4, -1, -1, -1, -1))
        singular = {b for b in range(p) if (4*a**3 + 27*b*b) % p == 0}
        self.assertEqual(singular, {2, 3})
        retained = [b for b in range(p) if general["omitted"](a, b) % p]
        self.assertEqual(retained, [0, 1, 4])
        self.assertEqual(sum(t*t for t in signed), 20)
        self.assertEqual(sum(signed[b]**2 for b in retained), 18)
        self.assertEqual(sum(signed[b] for b in retained), 2)
        for b in range(p):
            entry = general["coefficients"](a, b)[p]
            self.assertEqual(entry, signed[b] if b in retained else 0)

    def test_five_original_curves(self):
        self.assertEqual(traces(-1, 5), (-2, -2, 3, 3, -2))
        self.assertEqual(traces(1, 5), (2, -3, 2, 2, -3))
        self.assertEqual(traces(0, 5), (0,) * 5)
        self.assertEqual(traces(0, 5)[8 % 5], general["coefficients"](0, 8)[5])

    def test_mixed_columns(self):
        # Keep the two abscissas fixed while the constant varies.
        for p in ODD_PRIMES:
            for a in {0, 1, p - 1}:
                by_x = list(zip(*columns(a, p)))
                for x, col in enumerate(by_x):
                    self.assertEqual(sum(col), p)
                    for z, other in enumerate(by_x):
                        equal = (x**3 + a*x - z**3 - a*z) % p == 0
                        self.assertEqual(sum(i*j for i, j in zip(col, other)),
                                         p - 1 + p*equal, (p, a, x, z))

    def test_all_translations(self):
        for p in ODD_PRIMES:
            for a in range(p):
                with self.subTest(p=p, a=a):
                    affine = [sum(row) for row in columns(a, p)]
                    # Independent earlier scan, including the extra unit.
                    self.assertEqual([c + 1 for c in affine],
                                     [general["count"](a, b, p) for b in range(p)])
                    self.assertEqual(sum(affine), p*p)
                    signed = traces(a, p)
                    self.assertEqual(sum(signed), 0)
                    labels = [(x**3 + a*x) % p for x in range(p)]
                    pairs = sum(i == j for i in labels for j in labels)
                    self.assertEqual(sum(c*c for c in affine), (p - 1)*p*p + p*pairs)
                    energy = sum(t*t for t in signed)
                    self.assertEqual(energy, p*(pairs - p))
                    self.assertLessEqual(energy, 2*p*p)
                    if a == 0:
                        self.assertEqual(labels.count(0), 1)
                        self.assertLessEqual(energy, 2*p*(p - 1))

    def test_sixth_power_orbits(self):
        for p in ODD_PRIMES:
            values = traces(0, p)
            energy = sum(t*t for t in values)
            for b in range(1, p):
                with self.subTest(p=p, b=b):
                    fibers = Counter((b*u**6) % p for u in range(1, p))
                    self.assertNotIn(0, fibers)
                    self.assertEqual(sum(fibers.values()), p - 1)
                    self.assertLessEqual(max(fibers.values()), 6)
                    self.assertEqual({values[c] for c in fibers}, {values[b]})
                    packed = sum(num*values[c]**2 for c, num in fibers.items())
                    self.assertEqual(packed, (p - 1)*values[b]**2)
                    self.assertLessEqual(packed, 6*energy)
                    self.assertLessEqual(values[b]**2, 12*p)

    def test_original_coefficients_at_retained_primes(self):
        for a, b in [(-1, 1), (2, -1), (-1, 0), (0, 8), (0, -1)]:
            row = general["coefficients"](a, b)
            mask = general["omitted"](a, b)
            for p in ODD_PRIMES:
                if mask % p:
                    self.assertEqual(row[p], traces(a % p, p)[b % p])
                    if a == 0:
                        self.assertNotEqual(b % p, 0)
                        self.assertLessEqual(row[p]**2, 12*p)


if __name__ == "__main__":
    unittest.main()
