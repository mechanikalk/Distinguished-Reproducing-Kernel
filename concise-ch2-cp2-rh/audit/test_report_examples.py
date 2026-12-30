"""Finite checks of the hypotheses of report_criterion and sample_criterion, outside Lean."""
from itertools import product
import unittest

import test_agreement_example as large
from test_exact import finite
from test_live_inputs import small
from test_sample_tables import compare


def mul(x, y):
    # 0, 1, w, 1+w in F4. Nonzero labels are consecutive powers of w.
    return 0 if not x or not y else 1 + (x + y - 2) % 3


def plane(blank):
    points = list(product(range(4), repeat=2))
    if not blank:
        points.remove((0, 0))
    rows = [{j for j, (c, d) in enumerate(points) if (mul(a, c) ^ mul(b, d)) == 1}
            for a, b in points]
    return points, rows


class ReportExamples(unittest.TestCase):
    def check_table(self, rows, e, *, represent, gaps, common, triples, comparisons,
                    positive_return, unique_reading):
        cells, miss, witness, split, report, step, marks, count, _ = compare(rows)
        self.assertTrue(miss and witness and step and marks[e])
        self.assertEqual(count, gaps)
        self.assertEqual((cells, split, report), (represent,) * 3)
        self.assertEqual(small(rows, e),
                         ((True, True, represent, common, True), triples, comparisons))

        axes, reads, _, changes, positive, _, projection, unique = finite(rows)
        pts = range(len(rows))
        live = {k for k in pts if rows[k]}
        self.assertEqual(len(changes), 3 * len(live))
        self.assertEqual((positive, projection, unique),
                         (positive_return, represent, unique_reading))
        self.assertTrue(all((y in rows[x]) == (x in rows[y]) for x, y in product(pts, repeat=2)))
        missing = {(k, x) for k in live for x in pts
                   if all(reads[k][v] != reads[k][x] for v in axes[k])}
        boxed = {(k, x) for k, x in product(pts, repeat=2)
                 if (rows[k] == rows[x]) != (x in axes[k] and reads[k][x] == reads[k][k])}
        resolved = all(reads[k][x] or any(not rows[o] and reads[k][o] == reads[k][x]
                                          for o in pts) for k, x in product(pts, repeat=2))
        self.assertEqual(represent, not boxed and resolved)
        if resolved:
            def point(table):
                directions = [{y for y in pts if table[y] == row or not table[y] & row}
                              for row in table]
                return [{k for k, axis in enumerate(directions)
                         if x in axis and table[x] & axis == table[k] & axis} for x in pts]
            returned = point(rows)
            self.assertEqual(point(returned) == returned, not boxed)
        unequal = {(x, y) for x, y in product(pts, repeat=2)
                   if all(reads[k][x] != reads[k][y] for k in live)}
        return axes, missing, boxed, unequal

    def test_plane(self):
        for blank in (False, True):
            with self.subTest(blank=blank):
                points, rows = plane(blank)
                e = points.index((1, 0))
                axes, missing, boxed, unequal = self.check_table(
                    rows, e, represent=False, gaps=30, common=True,
                    triples=12, comparisons=2496 if blank else 540,
                    positive_return=False, unique_reading=True)
                self.assertFalse(unequal)
                self.assertEqual(rows.count(set()), int(blank))
                isotropic = {points.index((c, c)) for c in (1, 2, 3)}
                self.assertEqual({k for k, r in enumerate(rows) if r and not r & axes[k]},
                                 isotropic)
                self.assertIn((points.index((1, 1)), e), missing)
                self.assertEqual(len(missing), 36 if blank else 72)
                self.assertEqual({(k, x) for k, x in missing if x in rows[k]},
                                 {(k, x) for k in isotropic for x in rows[k]})
                self.assertEqual(sum(len(rows[k]) for k in isotropic), 12)
                self.assertEqual(boxed, {(k, x) for k in isotropic for x in axes[k] if x != k})
                self.assertEqual(len(boxed), 9 if blank else 6)

    def test_nine(self):
        # The nonzero part of the ten-point example, with index 3*i+u.
        rows = [{3*j + (-u-i*j) % 3 for j in range(3)} for i in range(3) for u in range(3)]
        _, missing, boxed, unequal = self.check_table(
            rows, 0, represent=True, gaps=18, common=False, triples=0, comparisons=0,
            positive_return=True, unique_reading=False)
        self.assertTrue(all(rows))
        self.assertFalse(missing or boxed)
        self.assertEqual(unequal, {(x, y) for x, y in product(range(9), repeat=2)
                                   if x // 3 == y // 3 and x != y})
        self.assertEqual(len(unequal), 18)

    def test_without_blank(self):
        # Delete the blank from the 64-point table, shifting all indices down one.
        rows = [{y - 1 for y in r} for r in large.row[1:]]
        axes, missing, boxed, unequal = self.check_table(
            rows, large.e - 1, represent=False, gaps=126, common=True,
            triples=816, comparisons=2939328, positive_return=True, unique_reading=False)
        self.assertFalse(boxed or unequal)
        self.assertTrue(all(len(r & axis) == 1 for r, axis in zip(rows, axes)))
        self.assertEqual(missing, {(k, x) for k, axis in enumerate(axes)
                                   for x, r in enumerate(rows) if not axis & r})
        self.assertEqual(len(missing), 936)


if __name__ == "__main__":
    unittest.main()
