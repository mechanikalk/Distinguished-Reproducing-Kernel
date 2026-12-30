"""Exact exchange tests and separate negative controls on the kernel data."""
from fractions import Fraction as Q
from itertools import product
import gzip
import json
import unittest

import check_match as audit
from check_match import NS, BRANCH, points
from test_lines import ANCHOR, expand, scale
from test_contact import roots

SHIFTS = (Q(1), Q(2), Q(-3, 5), Q(7, 4))
REFERENCES = (Q(-3), Q(0), Q(-7, 4), Q(1), Q(-4), Q(2, 7))


def change(s, d, x):
    return scale(s, d) - scale((x-1)**2, d)


class Coordinates(unittest.TestCase):
    def test_two_distinct_inputs(self):
        # At E=(1,3), G=(2,4) both ratios have to equal 1.
        for d, g in product(SHIFTS, repeat=2):
            self.assertEqual(change(Q(-3), d, Q(1))/3, 1)
            self.assertEqual(change(Q(-3), g, Q(2))/4, 1)
            for s in REFERENCES:
                self.assertEqual(change(s, d, Q(1))/3 == change(s, g, Q(2))/4, s == -3)

    def test_recover_without_a_reference_value(self):
        # Interpolate the mismatch using only measured areas at 0 and 1.
        # The sign of the slope and the column shifts are left free.
        for x, u in expand() - {ANCHOR}:
            r = x+2
            m = u/r
            y = m*m+2-x
            t = y+2
            self.assertEqual((m*t)**2, y**3+8)
            self.assertNotEqual(r, t)
            for d, g in product(SHIFTS, repeat=2):
                def mismatch(s):
                    return change(s, d, x)/r - change(s, g, y)/t
                intercept = mismatch(Q(0))
                slope = mismatch(Q(1)) - intercept
                self.assertNotEqual(slope, 0)
                s = -intercept/slope
                self.assertEqual(s, -3)
                self.assertEqual(mismatch(s), 0)
                self.assertEqual(change(s, d, x)/r, m*m)
                self.assertEqual(bool(roots(change(s, d, x))), bool(roots(r)))
                self.assertNotEqual(bool(roots(r)), bool(roots(t)))
                for z in REFERENCES:
                    self.assertEqual(mismatch(z), (z+3)*(1/t-1/r))

    def test_discarding_distinction(self):
        # Without distinct distances any reference passes on a repeated input.
        for s in REFERENCES:
            self.assertEqual(change(s, Q(1), Q(2))/4, change(s, Q(2), Q(2))/4)

    def test_discarding_normalization(self):
        for s in REFERENCES:
            self.assertNotEqual(change(s, Q(1), Q(1)), change(s, Q(2), Q(2)))

    def test_squares_alone_at_one_chord(self):
        # Even the same yes/no pattern at this pair need not fix the shift.
        for s in map(Q, (-3, -8)):
            self.assertFalse(roots(change(s, Q(1), Q(1))))
            self.assertTrue(roots(change(s, Q(2), Q(2))))
            self.assertEqual(change(s, Q(1), Q(1))/3 == change(s, Q(2), Q(2))/4, s == -3)


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.kinds = points.declarations(points.files(pkg=BRANCH), BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_full(self):
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_fit_assumes_order(self):
        self.data[NS+"BMFit"][3].append(NS+"BSDOrderOne")
        self.rejected("Dependent measurements")

    def test_fit_assumes_trace(self):
        self.data[NS+"BMFit"][3].append(NS+"BPTrace")
        self.rejected("Dependent measurements")

    def test_rank_assumes_fit(self):
        self.data[NS+"BMRank"][3].append(NS+"BMFit")
        self.rejected("Dependent measurements")

    def test_missing_comparisons(self):
        deps = self.data[NS+"BMLaw"][3]
        for short in ("BMFit", "BMRank", "BGOne", "BSDOrderOne", "BJGap"):
            with self.subTest(missing=short):
                index = deps.index(NS+short)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+short)

    def test_missing_public_law(self):
        self.data[audit.RESULT][3].remove(NS+"BMLaw")
        self.rejected("Missing statement component")

    def test_supplier_change(self):
        self.data[NS+"bg_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
