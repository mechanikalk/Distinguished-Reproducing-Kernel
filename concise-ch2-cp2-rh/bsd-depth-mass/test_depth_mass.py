"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_depth_mass as audit
from check_depth_mass import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BMd" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bmd_result")[0]

    def test_one_clearing(self):
        stmt = self.source("Base").split("def BMdAt")[1].split("theorem bmd_base")[0]
        self.assertIn("am_mul Q e o x x m", stmt)
        self.assertIn("BACovers Q e o m r", stmt)
        self.assertIn("BSpRough Q e o t (BAOnes Q e)) r) o x u", stmt)
        self.assertIn("BSpRough Q e o t (BSmSize Q e o G)) r) o m v", stmt)
        self.assertIn("IntrinsicSum Q j l s", stmt)
        self.assertIn("am_mul Q e o j u a ∧ am_mul Q e o s v b ∧ Within Q e o a b", stmt)

    def test_same_layer_and_scale(self):
        stmt = self.statement()
        self.assertLess(stmt.index("∃ k t p"), stmt.index("∀ i G"))
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E", stmt)
        self.assertIn("BMdGrowth Q e o G k ∧ BMdGrowth Q e o (BSpRough Q e o b G) k", stmt)
        self.assertIn("BOThin Q e o G → BClOften Q e o G t p ∧ "
                      "BClOften Q e o (BSpRough Q e o b G) t p", stmt)

    def test_actual_endpoints(self):
        stmt = self.source("Peaks").split("def BMdPeaks")[1].split("theorem bmd_peaks")[0]
        self.assertIn("∀ b, rc_count Q e o b → ∃ n u v", stmt)
        self.assertIn("Within Q e o b n ∧ BOScan Q e o (BSmSize Q e o G) o n u", stmt)
        self.assertIn("am_mul Q e o k u v ∧ Within Q e o n v", stmt)
        self.assertNotIn("BOThin", stmt)

    def test_square(self):
        stmt = self.source("Prime").split("theorem bmd_square")[1].split(":= by")[0]
        self.assertIn("am_mul Q e o i i J", stmt)
        self.assertIn("IntrinsicSum Q c J p", stmt)
        self.assertIn("(blank : G p x) (xo : SameRow Q x o)", stmt)
        self.assertIn("BSmSize Q e o G q b ∧ Within Q e o c b", stmt)
        self.assertNotIn("BUCoeff Q e o A B h p o", stmt)

    def test_band_scale(self):
        stmt = self.statement().split("BPyBand Q e o")[1].split("BClOften Q e o G u v")[0]
        self.assertLess(stmt.index("∃ u v"), stmt.index("∀ i G"))
        self.assertIn("Within Q e o i E", stmt)
        self.assertNotIn("BOThin", stmt)

    def test_negative_witness(self):
        stmt = self.statement()
        self.assertIn("BOThin Q e o G → ∀ U', BVOutside Q e o U'", stmt)
        self.assertIn("rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧ U' p", stmt)
        self.assertIn("Within Q e o d m ∧ G d y ∧ Smaller Q e o y o", self.source("Extract"))

    def test_same_prime_selection(self):
        stmt = self.source("Rank").split("def BMdRun")[1].split("theorem bmd_chain")[0]
        self.assertIn("∃ C F G, BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)
        self.assertLess(stmt.index("∃ C F G"), stmt.index("∀ t"))
        self.assertIn("∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h", stmt)
        self.assertIn("rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧ "
                      "BPySteps Q e o A B h p i C F G", stmt)
        self.assertIn("BMdRun Q e o A B h i → BUIndependent Q e o A B i", self.statement())
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i → "
                      "(BUIndependent Q e o A B i ↔ BMdRun Q e o A B h i)", self.statement())

    def test_grid_path_requires_freedom(self):
        key = NS + "BMdRun"
        self.assertIn(NS + "BUFree", points.lock.closure(self.data, NS + "BGdTest"))
        self.assertNotIn(NS + "BUFree", points.lock.closure(self.data, key))
        self.data[key][3].append(NS + "BGdTest")
        scopes = {n: points.lock.closure(self.data, n) for n in self.kinds}
        with self.assertRaisesRegex(ValueError, "Dependent measurements in BMdRun"):
            points.check_routes(self.data, scopes, BRANCH)

    def test_hidden_dependency(self):
        key = NS + "BMdAt"
        self.assertIn(NS + "BUFree", points.lock.closure(self.data, NS + "BInReach"))
        self.assertNotIn(NS + "BUFree", points.lock.closure(self.data, key))
        self.data[key][3].append(NS + "BInReach")
        scopes = {n: points.lock.closure(self.data, n) for n in self.kinds}
        with self.assertRaisesRegex(ValueError, "Dependent measurements in BMdAt"):
            points.check_routes(self.data, scopes, BRANCH)

    def test_finite_diagnostics(self):
        diagnostic = run_path(str(audit.HERE / "readings.py"))
        self.assertGreater(diagnostic["check"]()["shifted"], 0)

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
        self.data[NS+"bmd_result"][3].remove(NS+"bpy_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bpy_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bpy_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
