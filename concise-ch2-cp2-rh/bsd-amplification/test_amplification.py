"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_amplification as audit
from check_amplification import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BAm" + module + ".lean")).read_text().split())

    def test_weight_uses_one_total(self):
        obs = self.source("Reading").split("theorem bam_square")[0].split("def BAmReading")[1]
        self.assertIn("am_mul Q e o d d l ∧ am_mul Q e o p p m", obs)
        self.assertEqual(obs.count("BGdJump"), 4)
        for point in ("d b", "l r", "p x", "m y"):
            self.assertIn("BGdJump Q e o (BOTotal Q e o G) " + point, obs)
        self.assertIn("IntrinsicSum Q a b x ∧ am_mul Q e o a x z ∧ IntrinsicSum Q y g z", obs)
        for name in ("BORepeat", "BAOnes", "BOFades", "BUCoeff", "BUIndependent"):
            self.assertNotIn(name, obs)
        stmt = self.source("Return").split("theorem bam_result")[0]
        self.assertIn("∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧ CountDvd Q e o d h ∧ "
                      "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)
        self.assertIn("BAmReading Q e o G d p r g ↔ BOTotal Q e o (BAOnes Q e) i r ∧ "
                      "IntrinsicSum Q g r p", stmt)

    def test_same_selection_and_signs(self):
        stmt = self.source("Return").split("theorem bam_result")[0]
        self.assertIn("BUIndependent Q e o A B j ↔ ∃ C F x y z k, BVPick Q e o A B i C F ∧ "
                      "BUFree Q e o A B C x ∧ BUPoint Q e o A B x y ∧ ¬ Whole Q e o y ∧ "
                      "IntrinsicSum Q y z o ∧ rc_count Q e o k ∧ (∀ t, rc_count Q e o t → "
                      "BVOutside Q e o (fun p =>", stmt)
        self.assertIn("Within Q e o t b ∧ Within Q e o t r ∧ IntrinsicSum Q b r p", stmt)
        self.assertIn("BVCell Q e o p x y i₁ ∧ BVCell Q e o p x z j₁ ∧ ¬ SameRow Q i₁ j₁", stmt)
        self.assertIn("BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m", stmt)
        for ordinate in ("b", "r"):
            self.assertIn("am_mul Q e o u " + ordinate + " v → Within Q e o v p → Within Q e o u k", stmt)

    def test_past_and_future_on_the_same_progression(self):
        stmt = self.source("Return").split("theorem bam_result")[0].split("BUIndependent")[1]
        self.assertIn("CountDvd Q e o h m₁ ∧ (∀ X₀ Y₀, BVInsert Q F x y X₀ Y₀ → "
                      "∃ q₁ q₂ l₁ l₂, CountPrime Q e o q₁ ∧ CountPrime Q e o q₂ ∧ ¬ SameRow Q q₁ q₂", stmt)
        self.assertIn("¬ CountDvd Q e o q₁ h ∧ ¬ CountDvd Q e o q₂ h", stmt)
        self.assertIn("am_mul Q e o q₁ q₁ l₁ ∧ am_mul Q e o q₂ q₂ l₂ ∧ ∀ c", stmt)
        self.assertIn("Within Q e o l₁ c ∧ Within Q e o l₂ c ∧ BVAt Q e o q₁ Y₀ c ∧ "
                      "(∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → BVAt Q e o q₂ Z₀ c)", stmt)
        self.assertIn("∀ p, CountPrime Q e o p → Smaller Q e o c p → "
                      "¬ BVAt Q e o p Y₀ c ∧ ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → ¬ BVAt Q e o p Z₀ c", stmt)
        self.assertEqual(stmt.count("CongruentCount Q e o m₁ c a₁"), 2)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ↔", stmt)
        self.assertIn("∃ p a n v g x t s, BOrLoss Q e o A B h F G c p a n ∧ "
                      "BKAt Q e o (BODiv Q e o G) n p v ∧ BAmReading Q e o (BODiv Q e o G) d p r g ∧ "
                      "am_mul Q e o g v x ∧ am_mul Q e o k x t ∧ am_mul Q e o n n s ∧ Box Q e o t s", stmt)

    def test_size_and_comparison(self):
        stmt = self.source("Return").split("theorem bam_result")[0]
        self.assertIn("am_mul Q e o z c d → Within Q e o d p → am_mul Q e o k v x → "
                      "am_mul Q e o z x y → am_mul Q e o n n s → Box Q e o y s", stmt)
        self.assertIn("∀ c z t, rc_count Q e o c", stmt)
        self.assertIn("¬ Within Q e o p t ∧ BOrLoss Q e o A B h F G c p a n ∧ "
                      "am_mul Q e o z c d ∧ Within Q e o d p", stmt)
        self.assertIn("CountDivision Q e o p n c a → CountDivision Q e o q m c d → "
                      "BKAt Q e o G n p v → BKAt Q e o G m q u → am_mul Q e o q v x → "
                      "am_mul Q e o p u y → IntrinsicSum Q z y x → am_mul Q e o k z g → "
                      "am_mul Q e o n m t → Box Q e o g t", stmt)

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
        self.data[NS+"bam_result"][3].remove(NS+"bor_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bor_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bor_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
