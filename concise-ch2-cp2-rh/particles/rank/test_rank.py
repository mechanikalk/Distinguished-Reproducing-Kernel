"""Small exact checks of the column calculation and negative dependency tests."""
import gzip
import json
from math import comb
import unittest

import check_rank as check


def degree(coefficients, a, b):
    j = len(coefficients)-1
    return sum(c*a**(j-i)*b**i for i, c in enumerate(coefficients))


def column(u, v):
    return [tuple(comb(3, j)*comb(j, i)*u**(j-i)*v**i for i in range(j+1)) for j in range(4)]


def value(blocks, a, b):
    return sum(degree(block, a, b) for block in blocks)


# Every real and imaginary part in these tests is a small integer.
# Keep the common factors of four to avoid rounding in division.
turns = (1, -1, 1j, -1j)
points = ((0, 0), (1, 0), (0, 1), (1, 2), (1+1j, 2-1j), (-2, 1j))


class RankTests(unittest.TestCase):
    def test_column_expansion(self):
        for u, v in points:
            for a, b in points:
                self.assertEqual(value(column(u, v), a, b), (1+a*u+b*v)**3)

    def test_dual_extraction(self):
        # Project the point argument by total order, then the label by
        # transverse order. Every monomial is recovered independently.
        for a, b in points:
            for j in range(4):
                for i in range(j+1):
                    term = sum((r.conjugate()**j)*(s.conjugate()**i)*(1+r*(a+s*b))**3
                               for r in turns for s in turns)
                    self.assertEqual(term, 16*comb(3, j)*comb(j, i)*a**(j-i)*b**i)

    def test_readout_separates(self):
        slots = [(j, i) for j in range(4) for i in range(j+1)]
        for h in range(len(slots)):
            expected = [(k == h) for k in range(len(slots))]
            blocks = [[int((j, i) == slots[h]) for i in range(j+1)] for j in range(4)]
            samples = [(r, s, value(blocks, r, r*s)) for r in turns for s in turns]
            for (j, i), c in zip(slots, expected, strict=True):
                total = sum(r.conjugate()**j*s.conjugate()**i*y for r, s, y in samples)
                self.assertEqual(total, 16*c)

    def test_mixed_orders_need_scaling(self):
        # A transverse chart by itself cannot detect the difference a - 1.
        blocks = [(-1,), (1, 0), (0, 0, 0), (0, 0, 0, 0)]
        self.assertTrue(all(value(blocks, 1, s) == 0 for s in turns))
        self.assertNotEqual(value(blocks, -1, 0), 0)

    def test_last_cubic_slot(self):
        blocks = [tuple(1 for i in range(j+1)) for j in range(4)]
        changed = [*blocks[:-1], (1, 1, 1, 0)]
        for a, b in points:
            self.assertEqual(value(blocks, a, b) - value(changed, a, b), b**3)

    def test_comparison(self):
        for j, block in enumerate(column(1, 1)):
            available = [k for k, c in enumerate(block) if c]
            self.assertEqual(available, list(range(j+1)))
            paired = {(i, k) for i in available for k in available}
            self.assertEqual(len(paired), (j+1)**2)
            self.assertEqual(len(paired)-1, j*(j+2))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "rank"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_no_assumed_rank(self):
        for name, target in [("SectionChart", "SectionPower"), ("SectionReadout", "PlaneExpansion"),
                             ("particle_ten_realize", "ShellProjection"), ("particle_block_complete", "ZLabel"),
                             ("particle_block_realize", "ReportSlots"), ("ReportSlots", "SectionChart")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [*data[n][3], check.NS + target]
            with self.assertRaisesRegex(ValueError, "Circular|Assumed|presupposes"):
                check.selection(data)

    def test_required_steps(self):
        for name, target in [("particle_rank_census", "thermal_census_shape"),
                             ("particle_rank_census", "particle_exchange_spectrum"),
                             ("particle_rank_return", "particle_transfer_test"),
                             ("particle_plane_column", "particle_frame_pair"),
                             ("particle_label_slices", "particle_frame_dual"),
                             ("particle_slot_iff", "particle_slots_realize"),
                             ("particle_slot_iff", "particle_chart_complete"),
                             ("particle_direct_sum", "particle_parts_join"),
                             ("particle_ten_complete", "particle_plane_agree"),
                             ("particle_rank_model", "particle_rank_return")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if not v.endswith("." + target)]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)


if __name__ == "__main__":
    unittest.main()
