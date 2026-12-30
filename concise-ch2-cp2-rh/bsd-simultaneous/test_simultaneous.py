"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_simultaneous as audit
from check_simultaneous import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BSim" + module + ".lean")).read_text().split())

    def test_one_replacement_for_the_interval(self):
        stmt = self.source("Return").split("theorem bsim_result")[0]
        self.assertIn("∀ C F, BVPick Q e o A B i C F → ∀ u, BULive Q e o A B u → "
                      "BUFree Q e o A B C u → (∃ a, rc_count Q e o a ∧ ∀ b l t,", stmt)
        self.assertIn("∃ s x y z, rc_count Q e o s ∧ BUSpan Q e o A B C u x ∧ "
                      "BUFree Q e o A B C x ∧ ¬ BUSpan Q e o A B C x u ∧ "
                      "BSimRange Q e o A B h F G b l t s x y z", stmt)
        obs = self.source("Range").split("theorem bsim_range")[0]
        self.assertIn("Within Q e o p t → BPoAt Q e o p p x) ∧ ∃ d u, "
                      "BUPoint Q e o A B x y ∧ BUPoint Q e o A B x z ∧ IntrinsicSum Q y z o", obs)
        self.assertIn("CountCoprime Q e o u d ∧ am_mul Q e o d y u ∧ ∀ c,", obs)
        self.assertIn("am_mul Q e o d c v ∧ IntrinsicSum Q v u m ∧ "
                      "(∃ p, CountPrime Q e o p ∧ CountDvd Q e o p m) ∧ "
                      "∀ p, CountPrime Q e o p → (CountDvd Q e o p m ↔ BVAt Q e o p z c)", obs)

    def test_pair_and_disjointness(self):
        obs = self.source("Range").split("theorem bsim_range")[0]
        self.assertIn("¬ Within Q e o p t ∧ Within Q e o p s", obs)
        self.assertIn("Within Q e o a l → BVAt Q e o p z a → SameRow Q a c", obs)
        self.assertIn("Smaller Q e o l r ∧ IntrinsicSum Q c r p", obs)
        self.assertIn("BVCell Q e o p x z i₁ ∧ BVCell Q e o p x y j₁ ∧ ¬ SameRow Q i₁ j₁ ∧ "
                      "BOrLoss Q e o A B h F G c p a n ∧ BOrLoss Q e o A B h F G r p a m₁", obs)

    def test_original_generator_updates_both(self):
        run = self.source("Run").split("theorem bsim_run")[0]
        self.assertIn("R i C F G t → IntrinsicSum Q i e j → "
                      "BUPoint Q e o A B u v → BUFree Q e o A B C u", run)
        self.assertIn("Within Q e o t s → BSimRange Q e o A B h F G b l t s x y z", run)
        self.assertIn("R j (BUSpan Q e o A B C u) (BVInsert Q F u v) (BODiv Q e o G) s", run)
        stmt = self.source("Return").split("theorem bsim_result")[0]
        self.assertIn("BUIndependent Q e o A B i ↔ ∃ C F, ∃ G, "
                      "BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)
        self.assertEqual(stmt.count("∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b"), 2)
        self.assertEqual(stmt.count("Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s"), 2)

    def test_same_jump_and_same_signed_sum(self):
        stmt = self.source("Return").split("theorem bsim_result")[0]
        self.assertIn("BORepeat Q e o G j H → rc_count Q e o N → Within Q e o N l", stmt)
        self.assertIn("G p a ∧ H p v ∧ BGdJump Q e o (BOTotal Q e o G) p a ∧ "
                      "BGdJump Q e o (BOTotal Q e o H) p v ∧ IntrinsicSum Q a j v", stmt)
        self.assertIn("am_mul Q e o a r d ∧ am_mul Q e o j r m ∧ IntrinsicSum Q d m s", stmt)
        self.assertIn("BOrLoss Q e o A B h F G b₁ p a₁ n → BKAt Q e o H n p u →", stmt)
        self.assertIn("BKAt Q e o (fun q z => ∃ t, am_mul Q e o p q t ∧ H t z) n p v₁ ∧ "
                      "am_mul Q e o a u d₁ ∧ am_mul Q e o j u m₁ ∧ IntrinsicSum Q d₁ m₁ v₁", stmt)

    def test_actual_cell_and_full_multiplier(self):
        stmt = self.source("Return").split("theorem bsim_result")[0]
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ↔ ∀ k,", stmt)
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ c l t s x y z,", stmt)
        self.assertIn("BSimRange Q e o A B h F G c l t s x y z → ∀ p a n m v,", stmt)
        self.assertIn("BVAt Q e o p z c → IntrinsicSum Q n e m → BVCell Q e o p x z m → "
                      "BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v", stmt)
        self.assertIn("am_mul Q e o p v v₁ → am_mul Q e o k v₁ v₂ → "
                      "am_mul Q e o n n n₁ → Box Q e o v₂ n₁", stmt)
        run = self.source("Run").split("theorem bsim_run")[0]
        self.assertIn("am_mul Q e o g l d₁ → Within Q e o d₁ t → "
                      "am_mul Q e o k v v₁ → am_mul Q e o g v₁ v₂ →", run)
        self.assertNotIn("BOFades", run)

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
        self.data[NS+"bsim_result"][3].remove(NS+"bam_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bam_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bam_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
