"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_depth_signs as audit
from check_depth_signs import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BWs" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bws_result")[0]

    def test_same_layer(self):
        stmt = self.statement()
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G →", stmt)
        self.assertIn("(BOThin Q e o G → (∀ p, IntrinsicSum Q e e p → ∀ t", stmt)
        self.assertIn("BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t G)) p b n", stmt)
        self.assertIn("BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))", stmt)

    def test_shared_threshold(self):
        stmt = self.source("Together").split("def BWsTogether")[1].split("theorem")[0]
        self.assertLess(stmt.index("∃ b"), stmt.index("∀ n"))
        self.assertLess(stmt.index("∀ n"), stmt.index("∃ u"))
        self.assertLess(stmt.index("∃ u"), stmt.index("∀ l"))
        self.assertLess(stmt.index("∀ l"), stmt.index("∀ j H"))
        self.assertIn("Within Q e o j i →", stmt)
        self.assertIn("am_mul Q e o s l z → Within Q e o z x", stmt)

    def test_precise_filter(self):
        same = "¬ CountDvd Q e o p u ↔ ¬ CountDvd Q e o p t ∧ BWsSeen Q e o G n p"
        self.assertIn(same, self.statement())
        self.assertIn(same, self.source("Together"))
        self.assertIn("Within Q e o d n ∧ G d y ∧ Smaller Q e o y o", self.source("Keep1"))

    def test_same_endpoint_and_clearing(self):
        stmt = self.statement()
        for cut, row, out in (("u", "H", "x"), ("t", "G", "y")):
            self.assertIn(f"BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o "
                          f"{cut} {row})) l) o n {out}", stmt)
        self.assertIn("IntrinsicSum Q j r i", stmt)
        self.assertIn("IntrinsicSum Q d r k", stmt)
        self.assertIn("am_mul Q e o k x a → am_mul Q e o d y b → Within Q e o b a", stmt)

    def test_no_growth_needed_for_finite_bound(self):
        stmt = self.source("Across").split("theorem bws_across")[1].split(":= by")[0]
        for name in ("BOThin", "BOFades", "BUFree", "BUIndependent", "BAUnbounded"):
            self.assertNotIn(name, stmt)
        self.assertIn("¬ CountDvd Q e o p t → Within Q e o k p", stmt)

    def test_uniform_curve_test(self):
        stmt = self.statement().split("∀ b, rc_count Q e o b → ∃ s")[1].split("∀ U'")[0]
        self.assertLess(stmt.index("∀ p"), stmt.index("∀ x y z d u r"))
        self.assertIn("Within Q e o d b → Within Q e o r b → "
                      "(BUProbe Q e o A B p x y ↔ BUPoint Q e o A B x y)", stmt)
        self.assertIn("BWsTogether Q e o (BUCoeff Q e o A B h) i G s", stmt)

    def test_fixed_candidate(self):
        stmt = self.source("Detect").split("theorem bws_detect")[1].split(":= by")[0]
        self.assertIn("BUPoint Q e o A B x y ↔ ∀ t", stmt)
        self.assertIn("¬ SameRow Q t o → ∃ p", stmt)
        self.assertIn("BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ BUProbe Q e o A B p x y", stmt)
        self.assertNotIn("∃ x", stmt)
        self.assertNotIn("∃ y", stmt)

    def test_same_prime_selection(self):
        stmt = self.source("Rank").split("def BWsRun")[1].split("theorem bws_chain")[0]
        self.assertIn("∃ C F G, BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)
        self.assertLess(stmt.index("∃ C F G"), stmt.index("∀ t"))
        self.assertIn("BWsTogether Q e o (BUCoeff Q e o A B h) i G s ∧ ∀ d x", stmt)
        self.assertIn("BNpOnly Q e o (BSpRough Q e o s G) d x → Smaller Q e o x o →", stmt)
        self.assertIn("∃ p k, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h", stmt)
        self.assertIn("G d x ∧ BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ "
                      "BPySteps Q e o A B h p i C F G", stmt)
        self.assertIn("BWsRun Q e o A B h i → BUIndependent Q e o A B i", self.statement())
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i → "
                      "(BUIndependent Q e o A B i ↔ BWsRun Q e o A B h i)", self.statement())

    def test_grid_path_requires_freedom(self):
        key = NS + "BWsRun"
        self.assertIn(NS + "BUFree", points.lock.closure(self.data, NS + "BGdTest"))
        self.assertNotIn(NS + "BUFree", points.lock.closure(self.data, key))
        self.data[key][3].append(NS + "BGdTest")
        scopes = {n: points.lock.closure(self.data, n) for n in self.kinds}
        with self.assertRaisesRegex(ValueError, "Dependent measurements in BWsRun"):
            points.check_routes(self.data, scopes, BRANCH)

    def test_hidden_dependency(self):
        key = NS + "BWsTogether"
        self.assertIn(NS + "BUFree", points.lock.closure(self.data, NS + "BInReach"))
        self.assertNotIn(NS + "BUFree", points.lock.closure(self.data, key))
        self.data[key][3].append(NS + "BInReach")
        scopes = {n: points.lock.closure(self.data, n) for n in self.kinds}
        with self.assertRaisesRegex(ValueError, "Dependent measurements in BWsTogether"):
            points.check_routes(self.data, scopes, BRANCH)

    def test_finite_diagnostics(self):
        diagnostic = run_path(str(audit.HERE / "readings.py"))
        self.assertGreater(diagnostic["check"]()["restricted"], 0)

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
        self.data[NS+"bws_result"][3].remove(NS+"bmd_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bmd_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bmd_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
