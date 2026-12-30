"""Exact finite checks only. No inference about an eventual bound."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import unittest

data = run_path(str(Path(__file__).with_name("readings.py")))
G = data["G"]
two = data["tangent"](G)
four = data["tangent"](two)


class Examples(unittest.TestCase):
    def pair(self, p, inserted, proposed):
        hits = data["positions"]["cells"](0, 8, p)
        rows = data["scan"]["layers"](0, 8)
        totals = [data["scan"]["totals"](row) for row in rows[:4]]
        return data["observe"](p, hits, totals, [G, inserted], proposed)

    def test_repeated_intersections(self):
        self.assertEqual(two, (Fraction(-7, 4), Fraction(13, 8)))
        self.assertEqual(four, (Fraction(31073, 2704), Fraction(-5491823, 140608)))
        for source, target in ((G, two), (two, four)):
            x, y = source
            a, b = target
            m = (-b-y)/(a-x)
            self.assertEqual(m*m, x+x+a)
            self.assertEqual(2*m*y, 3*x*x)

    def test_both_orders_same_sums(self):
        self.assertEqual(self.pair(37, four, two), (138, 1285, 15341, 14194, 31))
        self.assertEqual(self.pair(37, two, four), (122, 1269, 15341, 14194, 31))

    def test_both_orders_different_widths(self):
        self.assertEqual(self.pair(43, four, two), (311, 1558, 43266, 42019, -29))
        self.assertEqual(self.pair(43, two, four), (202, 1707, 44771, 43266, 35))

    def test_either_sign_blocks(self):
        for point in (two, four):
            x, y = point
            for earlier in ((x, y), (x, -y)):
                self.assertIsNone(self.pair(43, earlier, point))

    def test_ordinate_transfer(self):
        self.assertEqual(data["transfer"](), ([694, 440, 828], 51738))

    def test_signed_omission(self):
        self.assertEqual(data["changes"](), dict(endpoints=115488, quadratic=267703,
                         leading=237034, balanced=87340, bounded=41639))

    def test_all_grids(self):
        self.assertEqual(data["check"](), (16, 32))


if __name__ == "__main__":
    unittest.main()
