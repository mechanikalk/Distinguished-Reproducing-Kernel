"""Exact product and orientation checks, plus proof-graph mutations."""
from fractions import Fraction
import gzip
from itertools import product
import json
import unittest

import check_composition as check


DOMAIN = {(j, i) for j in range(4) for i in range(j+1)}


def induced(first, second):
    """Propagate the two input readings by adjoining one primitive at a time."""
    values = {(0, 0): Fraction(0)}
    for j in range(1, 4):
        for i in range(j+1):
            paths = set()
            if i < j:
                paths.add(values[(j-1, i)]+first)
            if i:
                paths.add(values[(j-1, i-1)]+second)
            if len(paths) != 1:
                raise ValueError("Inconsistent products")
            values[j, i] = paths.pop()
    return values


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.low = Fraction(-1, 3)
        self.high = Fraction(2, 3)
        self.values = induced(self.low, self.high)

    def test_product_obstruction(self):
        # Imposing both square readings determines both preimages.
        a = b = self.low / 2
        self.assertEqual(a+a, self.low)
        self.assertEqual(b+b, self.low)
        self.assertNotEqual(a+b, self.high)

    def test_additive_extension(self):
        self.assertEqual(self.values.keys(), DOMAIN)
        for j, i in DOMAIN:
            self.assertEqual(3*self.values[j, i], 3*i-j)
        for (j, i), (k, m) in product(DOMAIN, repeat=2):
            if (j+k, i+m) in DOMAIN:
                self.assertEqual(self.values[j+k, i+m], self.values[j, i]+self.values[k, m])

    def test_orientation(self):
        swapped = induced(self.high, self.low)
        for j, i in DOMAIN:
            self.assertEqual(self.values[j, i] + self.values[j, j-i], Fraction(j, 3))
            self.assertEqual(swapped[j, i], self.values[j, j-i])
        self.assertNotEqual(swapped, self.values)

    def test_independent_constraints(self):
        # A common shift keeps the gap. Rescaling preserves the zero.
        shift = induced(self.low+1, self.high+1)
        twice = induced(2*self.low, 2*self.high)
        self.assertEqual(shift[1, 1]-shift[1, 0], 1)
        self.assertNotEqual(shift[3, 1], 0)
        self.assertEqual(twice[3, 1], 0)
        self.assertNotEqual(twice[1, 1]-twice[1, 0], 1)

    def test_cubic_trace(self):
        # In the complementary pair b=a^-1 and a^3=-1.
        gains = (2, 1, -1, -2, -1, 1)
        self.assertEqual({p for p in DOMAIN if self.values[p] == 0}, {(0, 0), (3, 1)})
        self.assertEqual([(self.values[3, i], gains[(3-2*i) % 6]) for i in range(4)],
                         [(-1, -2), (0, 1), (1, 1), (2, -2)])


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
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "required particle"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("return", "particle_factor_gap"), ("return", "particle_composition_obstruction"),
                            ("return", "particle_third_balance"), ("gain", "particle_third_census"),
                            ("frame", "particle_trace_lines"), ("frame", "particle_factor_complete"),
                            ("product", "particle_line_add"), ("product", "thermal_projection_iff"),
                            ("unique", "particle_line_domain"), ("unique", "particle_line_ten"),
                            ("select", "particle_composition_candidate"), ("center", "particle_line_ten"),
                            ("mirror", "particle_line_complement"), ("trace", "particle_line_ratio"),
                            ("cubes", "particle_composition_trace"), ("all", "particle_composition_neutral"),
                            ("model", "particle_composition_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_composition_" + start
                target = check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("ProductReading", "particle_composition_frame"),
                              ("ProductReading", "CensusGain"), ("Position", "ProductReading"),
                              ("particle_composition_candidate", "particle_third_balance"),
                              ("particle_composition_unique", "particle_composition_candidate"),
                              ("particle_composition_frame", "ProductReading"),
                              ("particle_composition_center", "particle_composition_select"),
                              ("particle_composition_obstruction", "CensusGain"),
                              ("particle_composition_trace", "ProductReading")):
            with self.subTest(component=start, injected=target):
                n, bad = check.NS + start, check.NS + target
                self.assertIn(bad, self.data)
                self.assertNotIn(bad, check.lock.closure(self.data, n))
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [*data[n][3], bad]
                with self.assertRaises(ValueError):
                    check.selection(data)


if __name__ == "__main__":
    unittest.main()
