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
        sig = self.data[key][2].replace("SameRow Q", "Origin Q", 1)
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

    def test_extra_import(self):
        for name in ["Init", "Std", "Lean", "Mathlib", "SectorTree"]:
            source = f"import {name}\nset_option autoImplicit false"
            with self.assertRaisesRegex(ValueError, "Unapproved"):
                check.lock.local_header(source, {"RHPolarSelection"})

    def test_unlisted_local_dependency(self):
        key = check.NS + "newPremise"
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + [key])
        data[key] = [key, "theorem", "False", [], []]
        with self.assertRaisesRegex(ValueError, "Unlisted selection"):
            check.validate(data, self.args, self.names)

    def test_branch_match_needs_construction(self):
        key = check.NS + "branch_match"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_normal"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_match"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_new_primitive_in_general_tree(self):
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.validate(data, self.args, self.names)

    def test_lost_second_table(self):
        key = check.NS + "branch_alternatives"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_other"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_alternatives"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_face_condition_changed(self):
        key = check.ENTRY
        sig = self.data[key][2].replace("K i j)", "L i j)", 1)
        self.assertTrue(sig != self.data[key][2])
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_lost_proof(self):
        key = check.ENTRY
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_examples"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_all_new_proofs_in_one_tree(self):
        scope = check.lock.closure(self.data, check.ENTRY)
        self.assertTrue({check.NS + n for n in self.names} - {check.MODEL} <= scope)
        self.assertEqual(self.args[check.MODEL], [])
        self.assertEqual([v[1] for v in self.args[check.ENTRY]], [False, False, True])


if __name__ == "__main__":
    unittest.main()
