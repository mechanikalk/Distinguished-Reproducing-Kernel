"""Regression tests for the boundary between a datum theorem and its model."""
import gzip
import json
import unittest

import check_complexity as check


class Boundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        rows, records, *_ = json.loads(cls.raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}
        cls.names = check.local_names()

    def change(self, key, column, value):
        row = list(self.data[key])
        row[column] = value
        return {**self.data, key: row}

    def test_inventory(self):
        summary, report = check.inventory(self.raw)
        self.assertEqual(summary, json.loads((check.SAVED / "summary.json").read_text()))
        self.assertEqual(report, (check.SAVED / "premises.md").read_text())

    def test_new_argument(self):
        for key in (check.ENTRY, check.MODEL):
            args = {**self.args, key: self.args[key] + [["h", True, "False", ["False"]]]}
            with self.assertRaisesRegex(ValueError, "Changed input|new premise"):
                check.validate(self.data, args, self.names)

    def test_mutated_projection(self):
        key = check.ENTRY
        sig = self.data[key][2].replace("Q k t ↔", "Q t k ↔", 1)
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_hidden_conclusion(self):
        key = check.ENTRY
        sig = self.data[key][2].replace("SectorNP₁", "SectorP", 1)
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_foreign_arithmetic(self):
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "Nat bypassed"):
            check.arithmetic_boundary(data)

    def test_model_bypass(self):
        data = self.change(check.MODEL, 3, self.data[check.MODEL][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "Nat bypassed"):
            check.arithmetic_boundary(data)

    def test_circular_verifier(self):
        key = check.NS + "SectorNP₁"
        data = self.change(key, 3, self.data[key][3] + [check.NS + "SectorP"])
        with self.assertRaisesRegex(ValueError, "dependencies of SectorNP₁"):
            check.validate(data, self.args, self.names)

    def test_column_cover_not_a_decision_oracle(self):
        key = check.NS + "SectorColumns"
        data = self.change(key, 3, self.data[key][3] + [check.NS + "SectorFind"])
        with self.assertRaisesRegex(ValueError, "dependencies of SectorColumns"):
            check.validate(data, self.args, self.names)

    def test_new_primitive_in_general_tree(self):
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "New foundation"):
            check.validate(data, self.args, self.names)

    def test_lost_proof(self):
        key = check.NS + "sector_classes"
        edges = [n for n in self.data[key][3] if n != check.NS + "sector_exists"]
        with self.assertRaisesRegex(ValueError, "Unreachable|dependencies"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_all_new_proofs_in_one_tree(self):
        scope = check.lock.closure(self.data, check.ENTRY)
        self.assertTrue({check.NS + n for n in self.names} - {check.MODEL} <= scope)
        self.assertEqual(self.args[check.MODEL], [])
        self.assertEqual([v[1] for v in self.args[check.ENTRY]], [False, False, True])


if __name__ == "__main__":
    unittest.main()
