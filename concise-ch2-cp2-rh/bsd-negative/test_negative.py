"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_negative as audit
from check_negative import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BNg" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bng_result")[0]

    def test_growth_at_each_layer(self):
        stmt = self.statement()
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →", stmt)
        self.assertEqual(stmt.count("G d x ∧ Smaller Q e o x o) ↔"), 2)
        self.assertIn("∀ b, rc_count Q e o b → ∃ m c a v r s,", stmt)
        self.assertIn("Within Q e o b m ∧ BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧ "
                      "am_mul Q e o k c v ∧ Within Q e o a v", stmt)
        self.assertIn("∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧ ∀ m r s c y,", stmt)
        self.assertIn("BClLoss Q e o G m r s c → am_mul Q e o l m y → Within Q e o y c", stmt)
        for name in ("BOFades", "BOThin", "BUClaim", "BUBSD"):
            self.assertNotIn(name + " Q e o", stmt)

    def test_actual_cut(self):
        stmt = self.statement()
        self.assertIn("¬ SameRow Q c o ↔ ∃ d y, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ "
                      "Within Q e o d m ∧ G d y ∧ Smaller Q e o y o", stmt)
        self.assertIn("BClLoss Q e o G n a p t → BClLoss Q e o G m b q c → "
                      "am_mul Q e o l n x → am_mul Q e o l m y → Within Q e o x t → Within Q e o y c", stmt)
        self.assertIn("am_mul Q e o d n m → BOTotal Q e o (BSmSize Q e o (BSpRough Q e o d G)) n a → "
                      "BClLoss Q e o G m b y c → Within Q e o a c", stmt)

    def test_crossing(self):
        stmt = self.statement()
        self.assertIn("BUCoeff Q e o A B h d x ∧ Smaller Q e o x o) ↔", stmt)
        self.assertIn("BClOften Q e o (BUCoeff Q e o A B h) u v", stmt)
        self.assertIn("rpow_at Q e o p j d → am_mul Q e o p d r → "
                      "BUCoeff Q e o A B h d u → BUCoeff Q e o A B h r v", stmt)
        self.assertIn("am_mul Q e o p r s → am_mul Q e o p u l → IntrinsicSum Q l b q → "
                      "IntrinsicSum Q q e t", stmt)
        self.assertIn("am_mul Q e o s n m → BOTotal Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) n a", stmt)
        ladder = self.source("Ladder").split("theorem bng_ladder")[1].split(":= by")[0]
        self.assertNotIn("BSpAvoid", ladder)
        self.assertEqual(ladder.count("CountDvd"), 1)

    def test_one_grid_through_all_depths(self):
        stmt = self.statement()
        self.assertIn("BPySteps Q e o A B h p i C F G → BARead Q e o A B p F c r", stmt)
        self.assertIn("IntrinsicSum Q c b s → Within Q e o p s → am_mul Q e o i i l → "
                      "am_mul Q e o b b k → IntrinsicSum Q l k t → Smaller Q e o t p", stmt)
        self.assertIn("am_mul Q e o p p q → Within Q e o j i → BORepeat Q e o (BUCoeff Q e o A B h) j H", stmt)
        self.assertIn("BUIndependent Q e o A B i ∧ (∀ a x u, BClLoss Q e o H q a x u → ¬ SameRow Q u o)", stmt)

    def test_finite_diagnostics(self):
        examples = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(examples["check"](), (36000, 32558, 367, 44, 304, 323))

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
        self.data[NS+"bng_result"][3].remove(NS+"bmv_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bmv_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bmv_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
