"""Exact finite examples for the grid comparison. Lean uses no Python data."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import unittest

readings = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
general = readings["general"]


def grid(A, B, p):
    """The index t starts at one. Its predecessor is x + p*y."""
    return {1 + x + p*y: (x, y) for y in range(p) for x in range(p)
            if (x**3 + A*x + B - y*y) % p == 0}


def cell(p, x, y):
    def reduced(row):
        return row.numerator * pow(row.denominator, -1, p) % p
    return 1 + reduced(x) + p*reduced(y)


def jump(row, p):
    return row[p] - 2*row[p-1] + row[p-2]


class Grids(unittest.TestCase):
    p = 131
    x = Fraction(1, 4)
    y = Fraction(7, 8)

    def test_two_columns_pin_the_bounded_inputs(self):
        p = self.p
        hits = grid(-1, 1, p)
        self.assertEqual([hits[i] for i in (132, 133)], [(0, 1), (1, 1)])
        candidates = range(-(p//2), p//2+1)
        self.assertEqual([(a, b) for a in candidates for b in candidates
                          if all(general["error"](a, b, x, y) % p == 0
                                 for x, y in (hits[132], hits[133]))], [(-1, 1)])
        # Lifting the range restriction leaves a different equation.
        self.assertEqual(grid(-1+p, 1, p), hits)
        # Two signs sharing one abscissa do not pin A.
        self.assertTrue({132, 1+p*(p-1)} <= hits.keys() & grid(2, 1, p).keys())

    def test_single_hit_with_and_without_the_bound(self):
        p, x, y = self.p, self.x, self.y
        self.assertNotEqual(general["omitted"](-1, 1) % p, 0)
        hits = grid(-1, 1, p)
        self.assertEqual(len(hits), 146)
        self.assertEqual(cell(p, x, y), 6584)
        self.assertEqual(hits[6584], (33, 50))
        self.assertEqual(2*(2*x), 1)
        self.assertEqual((64*(x**3-x+1), 64*y*y), (49, 49))
        other = x+p
        self.assertEqual(cell(p, other, y), 6584)
        self.assertNotEqual(general["error"](-1, 1, other, y), 0)
        self.assertGreater(64*(other**3-other+1), p)
        # Allowing one side to reach p admits a false positive at a retained prime.
        self.assertNotEqual(general["omitted"](1, 7) % 7, 0)
        self.assertEqual(grid(1, 7, 7)[1], (0, 0))
        self.assertEqual(general["error"](1, 7, 0, 0), 7)

    def test_signed_reading_and_successive_spans(self):
        p, x, y = self.p, self.x, self.y
        hits = grid(-1, 1, p)
        rows = readings["layers"](-1, 1)
        total = readings["totals"](rows[1])
        self.assertEqual(total[p-2:p+1], (-115, -161, -221))
        self.assertEqual(jump(total, p), -14)
        self.assertEqual(len(hits.keys() - {6584}) + jump(total, p), p)
        # The point and its tangent intersection have different cells. The line
        # closure of the point already contains the second abscissa.
        slope = Fraction(-1, 2)
        self.assertEqual(hits[132], (0, 1))
        self.assertEqual(1 + slope*x, y)
        self.assertEqual(0+0+x, slope*slope)
        next_total = readings["totals"](rows[2])
        self.assertEqual(jump(next_total, p), -13)
        self.assertEqual(len(hits.keys() - {132, 6584}) + jump(next_total, p), p)

    def test_retained_and_omitted_primes(self):
        for A, B in readings["CURVES"]:
            mask = general["omitted"](A, B)
            for i, row in enumerate(readings["layers"](A, B)[:5]):
                total = readings["totals"](row)
                for p in general["PRIMES"][:40]:
                    expected = i if mask % p == 0 else p-len(grid(A, B, p))+i
                    self.assertEqual(jump(total, p), expected, (A, B, p, i))

    def test_counts_can_agree_without_the_positions(self):
        p = self.p
        old, new = grid(-1, 1, p), grid(-16, 64, p)
        self.assertEqual({(4*x % p, 8*y % p) for x, y in old.values()}, set(new.values()))
        self.assertNotEqual(old, new)
        self.assertEqual((sum(old), sum(new)), (1262023, 1261885))
        self.assertEqual(readings["layers"](-1, 1), readings["layers"](-16, 64))


if __name__ == "__main__":
    unittest.main()
