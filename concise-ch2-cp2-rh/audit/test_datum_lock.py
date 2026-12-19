"""Negative controls for premise drift in saved kernel inventories."""
import gzip
import json
import unittest

import datum_lock as lock


class DatumLockTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((lock.ROOT / "verification/incidence-line/kernel.json.gz").read_bytes())
        rows, records, *_ = json.loads(raw)
        cls.entry = lock.NS + "incidence_line"
        cls.data = {r[0]: r for r in rows}
        cls.binders = {r[0]: r[1] for r in records}

    def test_current_result(self):
        lock.validate(self.data, self.binders, [self.entry])

    def test_same_constants_different_condition(self):
        row = list(self.data[self.entry])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        with self.assertRaisesRegex(ValueError, "Changed input"):
            lock.validate({**self.data, self.entry: row}, self.binders, [self.entry])

    def test_one_extra_assumption(self):
        args = self.binders[self.entry] + [["growth", True, "Exists", ["Exists"]]]
        with self.assertRaisesRegex(ValueError, "Changed input"):
            lock.validate(self.data, {**self.binders, self.entry: args}, [self.entry])

    def test_changed_input_definition(self):
        n = lock.NS + "SameViews"
        row = list(self.data[n])
        row[3] = row[3] + ["And"]
        with self.assertRaisesRegex(ValueError, "Changed selection"):
            lock.validate({**self.data, n: row}, self.binders, [self.entry])

    def test_unused_selection(self):
        row = list(self.data[self.entry])
        row[3] = []
        with self.assertRaisesRegex(ValueError, "No path"):
            lock.validate({**self.data, self.entry: row}, self.binders, [self.entry])


if __name__ == "__main__":
    unittest.main()
