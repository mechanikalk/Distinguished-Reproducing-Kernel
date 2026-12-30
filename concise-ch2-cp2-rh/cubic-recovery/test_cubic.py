"""Negative controls for the graph, competing relation and proof inventory."""
import gzip
import json
import unittest

import check_cubic as c


class CubicTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((c.SAVED / "kernel.json.gz").read_bytes())
        cls.notation = c.FILES[0].read_text()
        cls.comparison = c.FILES[4].read_text()

    def test_locked_formulas(self):
        c.compare_definitions(self.notation, self.comparison)
        for before, after in (("Q o a x y", "Q o x a y"), ("R e t", "R x t"),
                              ("e r b a", "e r e a"), ("e c d r", "e c c r")):
            with self.subTest(change=before), self.assertRaisesRegex(ValueError, "Changed cubic"):
                c.compare_definitions(self.notation.replace(before, after), self.comparison)

    def test_weakened_competitor(self):
        with self.assertRaisesRegex(ValueError, "Altered datum"):
            c.compare_definitions(self.notation, self.comparison.replace("Q t z", "Q k t"))

    def test_extra_graph_premise(self):
        doc = json.loads(self.raw)
        args = next(r[1] for r in doc[1] if r[0] == c.NS + "cr_obstruction")
        args.append(["unit", True, "other", []])
        with self.assertRaisesRegex(ValueError, "Added graph premise"):
            c.inspect(json.dumps(doc))

    def test_borrowed_arithmetic(self):
        doc = json.loads(self.raw)
        entry = next(r for r in doc[0] if r[0] == c.ENTRY)
        entry[3].append("Nat.mul")
        with self.assertRaisesRegex(ValueError, "Additional host"):
            c.inspect(json.dumps(doc))

    def test_lost_shear(self):
        doc = json.loads(self.raw)
        for row in doc[0]:
            if c.NS + "cr_compare" in row[3]:
                row[3].remove(c.NS + "cr_compare")
        with self.assertRaisesRegex(ValueError, "Unexpected proof dependencies"):
            c.inspect(json.dumps(doc))


if __name__ == "__main__":
    unittest.main()
