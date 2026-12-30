"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_cancellation as audit
from check_cancellation import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BCl" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bcl_result")[0]

    def test_same_layer(self):
        stmt = self.statement()
        self.assertIn("∀ A B, Whole Q e o A → Whole Q e o B → "
                      "∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → "
                      "(∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → "
                      "BCnSample Q e o (BUCoeff Q e o A B h) G i ∧ "
                      "(∀ m, rc_count Q e o m → ¬ SameRow Q m o → "
                      "∃ a x c, BClLoss Q e o G m a x c ∧", stmt)
        self.assertIn("∀ g j H b y d, BUMask Q e o A B g → SameRow Q i j → "
                      "BORepeat Q e o (BUCoeff Q e o A B g) j H → BClLoss Q e o H m b y d → "
                      "SameRow Q a b ∧ SameRow Q x y ∧ SameRow Q c d) ∧ "
                      "∀ H, BVList Q e o A B i H → BVOutside Q e o (BCnMark Q e o A B h i H G))", stmt)
        self.assertIn("(Within Q e o u v ∧ IntrinsicSum Q u u c) ∨ "
                      "(Within Q e o v u ∧ IntrinsicSum Q v v c)", stmt)
        self.assertIn("((SameRow Q A o ∨ SameRow Q B o) → ∀ U, BVOutside Q e o U → "
                      "∀ t, rc_count Q e o t → ¬ SameRow Q t o → "
                      "∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ "
                      "BUCoeff Q e o A B h p o ∧ U p ∧ BClAt Q e o (BUCoeff Q e o A B h) p)", stmt)

    def test_no_independence_premise(self):
        for name in ("Center", "Often", "Save", "At", "Forced"):
            for bad in ("BUFree", "BUAdvance", "BUIndependent", "BUClaim", "BUBSD"):
                self.assertNotIn(bad, self.source(name))

    def test_joint_witnesses(self):
        src = self.source("Pair")
        self.assertIn("BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧ "
                      "BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a", src)
        self.assertIn("BUCoeff Q e o o B h p o ∧ BClAt Q e o (BUCoeff Q e o o B h) p ∧ "
                      "BClCheck Q e o o B h G x y p ∧ BClCheck Q e o o B h G a o p ∧", src)
        self.assertIn("SameRow Q b c ∧ ¬ SameRow Q u v", src)

    def test_same_loss(self):
        src = self.source("Late")
        self.assertIn("BOTotal Q e o (BSmSize Q e o F) m a ∧ BSmSize Q e o (BOTotal Q e o F) m x ∧ "
                      "rc_count Q e o c ∧ IntrinsicSum Q x c a", src)
        self.assertIn("BClLoss Q e o F m a x c ∧ am_mul Q e o m m r ∧ am_mul Q e o K' c u ∧ "
                      "am_mul Q e o L' c v ∧ Within Q e o r u ∧ Within Q e o a v", src)
        self.assertIn("∀ G, BORepeat Q e o F e G → BClFlip Q e o G d ∧ BClFraction Q e o G L'",
                      self.source("At"))

    def test_finite_diagnostics(self):
        from runpy import run_path
        verify = run_path(str(audit.HERE / "readings.py"))["verify"]
        self.assertEqual(verify(), dict(layers=4, flips=120, divisible=20,
                                        savings=120, bounds=60))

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
        self.data[NS+"bcl_result"][3].remove(NS+"bob_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bob_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bob_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
