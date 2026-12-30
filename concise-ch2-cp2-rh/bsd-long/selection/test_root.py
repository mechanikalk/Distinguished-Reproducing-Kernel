"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_root as audit
from check_root import BRANCH, NS, points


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

    def source(self, module):
        return " ".join((audit.HERE / ("BRoot" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem broot_result")[0]

    def test_same_equation(self):
        stmt = self.statement()
        self.assertIn("∀ a, BUPoint Q e o A B a o → "
                      "(∀ x, BUSpan Q e o A B (fun _ => False) a x ↔ SameRow Q x a) ∧ "
                      "¬ BUFree Q e o A B (fun _ => False) a", stmt)
        self.assertIn("am_mul Q e o n n d ∧ IntrinsicSum Q x n t ∧ am_mul Q e o d t e ∧ "
                      "IntrinsicSum Q n a o", stmt)
        self.assertIn("BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧ "
                      "BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a ∧ "
                      "BUIndependent Q e o o B e ∧ ¬ SameRow Q x a", stmt)
        self.assertIn("∃ G, BORepeat Q e o (BUCoeff Q e o o B h) e G", stmt)
        self.assertIn("∀ G, BORepeat Q e o (BUCoeff Q e o o B h) e G →", stmt)

    def test_same_omission_for_all_readings(self):
        stmt = self.statement()
        joint = stmt.split("BVOutside Q e o (fun p =>")[1].split("(∃ G, BORepeat")[0]
        self.assertIn("SameRow Q b c ∧ ¬ SameRow Q u v", joint)
        self.assertIn("∀ G, BLongAt Q e o o B (BVInsert Q (fun _ _ => False) x y) G p ↔ "
                      "BLongAt Q e o o B (BVInsert Q (fun _ _ => False) a o) G p", joint)

    def test_rejection_scope(self):
        self.assertIn("¬ (∀ u v, BUPoint Q e o o B u v → "
                      "(BUFree Q e o o B (fun _ => False) u ↔ "
                      "BVOutside Q e o (BLongAt Q e o o B (BVInsert Q (fun _ _ => False) u v) G) ∧ "
                      "BOThin Q e o G))", self.statement())

    def test_finite_diagnostics(self):
        from runpy import run_path
        examples = run_path(str(audit.HERE / "example.py"))["examples"]
        cases = dict(examples())
        self.assertEqual(len(cases), 8)
        self.assertEqual(cases[5], [(4, 4, 60), (8, 4, 56), (23, 4, 41)])
        self.assertEqual(cases[13][1], cases[13][2])

    def test_measurements_do_not_use_the_conclusion(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, forbidden in audit.INDEPENDENT.items():
            for bad in forbidden:
                with self.subTest(name=name, bad=bad):
                    key = NS + name
                    self.assertNotIn(NS + bad, scopes[key])
                    scopes[key].add(NS + bad)
                    try:
                        with self.assertRaisesRegex(ValueError, "Dependent measurements in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        scopes[key].remove(NS + bad)

    def test_missing_statement_components(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, parts in audit.STATEMENTS.items():
            row = self.data[NS + name]
            deps = row[3 if row[1] == "definition" else 4]
            for part in parts:
                with self.subTest(name=name, part=part):
                    idx = deps.index(part if "." in part else NS + part)
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing statement component in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        deps.insert(idx, removed)

    def test_direct_use(self):
        records = {row[0]: row for row in self.kernel[1]}
        for name, dependencies in audit.DIRECT.items():
            deps = self.data[NS + name][3]
            for dependency in dependencies:
                with self.subTest(name=name, dependency=dependency):
                    idx = deps.index(NS + dependency)
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing supplier for " + name):
                            audit.check_predecessors(self.data, records)
                    finally:
                        deps.insert(idx, removed)

    def test_preceding_result_removed(self):
        self.data[NS+"broot_result"][3].remove(NS+"blong_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"blong_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"blong_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
