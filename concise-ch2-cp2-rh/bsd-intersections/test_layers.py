"""Exact denominator checks for both signs of rational secants."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path
import unittest


HERE = Path(__file__).resolve().parent
third = run_path(str(HERE / "corners.py"))["third"]
points = run_path(str(HERE.parent / "bsd-poles/readings.py"))["points"]


def depth(x):
    b = x.denominator
    return (b & -b).bit_length()-1


def sample(A, B):
    rows = {x: y for x, y in points(A, B)}
    for x, y in tuple(rows.items()):
        if depth(x):
            for _ in range(3):
                contact = third(A, B, (x, y), (x, y))
                other = third(A, B, (x, -y), contact)
                rows.update((contact, other))
                x, y = contact
    return rows.items()


class Layers(unittest.TestCase):
    def test_signed_secants(self):
        equal = unequal = mixed = 0
        for A, B in ((0, 8), (-7, 10), (-1, 1), (-1, 0), (2, 3), (-4, 1), (-13, 13)):
            for (x, y), R in combinations(sample(A, B), 2):
                d, e = sorted((depth(x), depth(R[0])))
                if e == 0:
                    continue
                low, high = sorted(depth(third(A, B, (x, s*y), R)[0]) for s in (1, -1))
                if d == e:
                    self.assertEqual(low, d+2)
                    self.assertGreaterEqual(high, d+4)
                    equal += 2
                else:
                    self.assertEqual((low, high), (d, d))
                    unequal += 2 if d else 0
                    mixed += 0 if d else 2
        self.assertEqual((equal, unequal, mixed), (370, 1688, 2660))

    def test_zero_depth_exception(self):
        P, R = (Fraction(-2), Fraction(0)), (Fraction(1), Fraction(3))
        self.assertEqual(third(0, 8, P, R), (2, 4))


if __name__ == "__main__":
    unittest.main()
