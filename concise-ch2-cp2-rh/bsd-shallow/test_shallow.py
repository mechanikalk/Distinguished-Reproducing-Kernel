"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_shallow as audit
from check_shallow import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BHq" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bhq_result")[0]

    def test_same_table(self):
        stmt = self.statement()
        self.assertIn("BHqChain Q e o A B i (BOTotal Q e o G) k C ↔ BUChain Q e o A B k C", stmt)
        self.assertIn("BUIndependent Q e o A B i ↔ BHqRank Q e o A B (BOTotal Q e o G)", stmt)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o G", stmt)
        self.assertNotIn("BHqRank Q e o A B (BOTotal Q e o G) ↔ BOThin", stmt)

    def test_common_exclusion(self):
        stmt = self.statement().split("∀ s F,")[1].split("∀ i G,")[0]
        self.assertLess(stmt.index("∀ x y"), stmt.index("BVOutside"))
        self.assertLess(stmt.index("BVOutside"), stmt.index("∀ i G d r"))
        self.assertNotIn("BUPoint", stmt.split("BVOutside")[0])
        self.assertIn("IntrinsicSum Q s d i → IntrinsicSum Q d e r → ∀ u,", stmt)
        self.assertIn("SameRow Q d u", stmt)
        self.assertIn("SameRow Q r u", stmt)

    def test_same_prime_and_marks(self):
        new = self.source("Single").split("def BHqNew")[1].split("theorem bhq_new")[0]
        self.assertIn("BVOutside Q e o (fun p => BHqAt Q e o A B i "
                      "(BVInsert Q (fun _ _ => False) a b) T p → BHqAt Q e o A B d "
                      "(BVInsert Q (BVInsert Q (fun _ _ => False) a b) x y) T p)", new)
        self.assertLess(new.index("∃ y"), new.index("∀ a b"))
        self.assertNotIn("BUPoint", new)
        self.assertNotIn("BUFree", new)

    def test_actual_depth(self):
        stmt = self.source("Rank").split("def BHqRank")[1].split("theorem bhq_rank")[0]
        self.assertIn("IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ BGdJump Q e o T n j ∧ "
                      "BHqChain Q e o A B j T j C", stmt)

    def test_reversed_span(self):
        stmt = self.source("Step").split("def BHqStep")[1].split("theorem bhq_step")[0]
        self.assertIn("BUSpan Q e o A B C y z ∧ BHqNew Q e o A B i T C z ∧ "
                      "BHqNew Q e o A B i T (BUSpan Q e o A B C z) y", stmt)

    def test_first_step(self):
        first = self.source("First").split("BUIndependent Q e o A B e ↔")[1].split(":= by")[0]
        self.assertIn("BPoAt Q e o n n x", first)
        self.assertIn("BHqAt Q e o A B e", first)
        for name in ("BUPoint", "BUFree", "BUChain", "BUSpan", "BVPick", "BOThin"):
            self.assertNotIn(name, first)

    def test_support(self):
        stmt = self.statement().split("BOThin Q e o G →")[1].split("∀ G, BORepeat")[0]
        self.assertLess(stmt.index("∀ x y"), stmt.index("∀ t"))
        self.assertLess(stmt.index("∀ t"), stmt.index("∃ p"))
        self.assertIn("BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ "
                      "BHqAt Q e o A B d (BVInsert Q F x y) (BOTotal Q e o G) p", stmt)

    def test_finite_diagnostics(self):
        diagnostic = run_path(str(audit.HERE / "readings.py"))
        checks = diagnostic["check"]()
        for key in ("new collisions", "old collisions", "accidental hits", "separated"):
            self.assertGreater(checks[key], 0)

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
        self.data[NS+"bhq_result"][3].remove(NS+"bws_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bws_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bws_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
