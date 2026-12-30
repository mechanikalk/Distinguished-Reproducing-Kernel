"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_paired_powers as audit
from check_paired_powers import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BPy" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bpy_result")[0]

    def test_paired_columns(self):
        stmt = self.statement()
        self.assertIn("rpow_at Q e o p k a → rpow_at Q e o r k b", stmt)
        self.assertIn("G a x → G m u → G c y → G t z → BEEq Q e o p v y u x z", stmt)
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B g) i I ∧ "
                      "(BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o I) ∧ ¬ BClFlip Q e o I d", stmt)

    def test_common_bound(self):
        stmt = self.source("Band").split("theorem bpy_band")[0]
        self.assertIn("am_mul Q e o p p d ∧ am_mul Q e o J J q", stmt)
        self.assertIn("rpow_at Q e o d k a ∧ rpow_at Q e o q k b ∧ Within Q e o k b", stmt)
        self.assertIn("am_mul Q e o d a n ∧ IntrinsicSum Q n n t", stmt)
        self.assertIn("∀ m, rc_count Q e o m → Within Q e o t m", stmt)
        self.assertIn("BClLoss Q e o G m y z c → am_mul Q e o m b u → Within Q e o u c", stmt)
        self.assertLess(stmt.index("∃ a b n t"), stmt.rindex("∀ i G"))

    def test_steps(self):
        stmt = self.source("Steps").split("def BPySteps")[1].split("theorem bpy_steps")[0]
        self.assertIn("R j I U H", stmt)
        self.assertIn("BPyStep Q e o A B p U H x y", stmt)
        self.assertIn("BSgMeet Q e o A B n t I (BODiv Q e o H) x y", stmt)
        self.assertIn("IntrinsicSum Q e e n → rpow_at Q e o n a b → am_mul Q e o n b t", stmt)
        for forbidden in ("BInReach", "BUFree", "BUIndependent", "BOFades", "BOThin"):
            self.assertNotIn(forbidden, stmt)
        self.assertIn("R k (BUSpan Q e o A B I x) (BVInsert Q U x y) (BODiv Q e o H)", stmt)

    def test_paired_jumps(self):
        stmt = self.source("Step").split("theorem bpy_step")[0]
        self.assertIn("IntrinsicSum Q b e a ∧ IntrinsicSum Q u t s", stmt)
        self.assertIn("BGdJump Q e o (BOTotal Q e o G) p v ∧ "
                      "BGdJump Q e o (BOTotal Q e o (BODiv Q e o G)) p z", stmt)
        self.assertIn("IntrinsicSum Q a v p ∧ IntrinsicSum Q b z p ∧ IntrinsicSum Q v e z", stmt)

    def test_joint(self):
        stmt = self.statement()
        self.assertIn("∀ C F, BVPick Q e o A B i C F ↔ ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)
        self.assertIn("BGdTest Q e o f K L A B p (BOTotal Q e o G) C F ∧ BPySteps Q e o A B h p i C F G ∧ "
                      "BPyBand Q e o (BUCoeff Q e o A B h) J p", stmt)

    def test_same_depth(self):
        stmt = self.statement()
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BVOutside", stmt)
        self.assertIn("BOThin Q e o G → ¬ BVOutside Q e o (fun p => ∀ k a x, "
                      "rpow_at Q e o p k a → G a x → rc_count Q e o x)", stmt)

    def test_hidden_dependency(self):
        key = NS + "BPySteps"
        self.assertIn(NS + "BUFree", points.lock.closure(self.data, NS + "BInReach"))
        self.assertNotIn(NS + "BUFree", points.lock.closure(self.data, key))
        self.data[key][3].append(NS + "BInReach")
        scopes = {n: points.lock.closure(self.data, n) for n in self.kinds}
        with self.assertRaisesRegex(ValueError, "Dependent measurements in BPySteps"):
            points.check_routes(self.data, scopes, BRANCH)

    def test_finite_diagnostics(self):
        diagnostic = run_path(str(audit.HERE / "readings.py"))
        diagnostic["check"]()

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
        self.data[NS+"bpy_result"][3].remove(NS+"bcl_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bcl_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bcl_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
