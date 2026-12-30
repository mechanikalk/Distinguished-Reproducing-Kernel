"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_ordinates as audit
from check_ordinates import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BOr" + module + ".lean")).read_text().split())

    def test_same_layer_and_cell(self):
        obs = self.source("Loss").split("theorem bor_loss")[0]
        self.assertIn("CountDivision Q e o p n c a", obs)
        self.assertIn("IntrinsicSum Q n e t", obs)
        self.assertIn("CountRead Q e o (BVLeft Q e o A B p F) m l s", obs)
        self.assertIn("(fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i t) m b u", obs)
        self.assertIn("IntrinsicSum Q b e l ∧ IntrinsicSum Q u t s", obs)
        self.assertIn("BGdJump Q e o (BOTotal Q e o G) p x", obs)
        self.assertIn("BGdJump Q e o (BOTotal Q e o (BODiv Q e o G)) p y", obs)
        self.assertIn("IntrinsicSum Q l x p ∧ IntrinsicSum Q b y p", obs)

    def test_order_of_choices_and_both_signs(self):
        stmt = self.source("Return").split("theorem bor_result")[0]
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)
        self.assertIn("BUIndependent Q e o A B j ↔ ∃ C F x y z, BVPick Q e o A B i C F ∧ "
                      "BUFree Q e o A B C x ∧ BUPoint Q e o A B x y ∧ ¬ Whole Q e o y ∧ "
                      "IntrinsicSum Q y z o ∧ ∀ d, rc_count Q e o d → BVOutside Q e o (fun p =>", stmt)
        self.assertIn("Within Q e o d b ∧ Within Q e o d r ∧ IntrinsicSum Q b r p", stmt)
        self.assertIn("BVCell Q e o p x y t ∧ BVCell Q e o p x z u ∧ ¬ SameRow Q t u", stmt)
        self.assertIn("BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m", stmt)

    def test_one_hit_has_the_prime_factor(self):
        stmt = self.source("Return").split("theorem bor_result")[0]
        bound = "am_mul Q e o p v x ∧ am_mul Q e o k x g ∧ am_mul Q e o n n z"
        self.assertIn("BOrLoss Q e o A B h (fun _ _ => False) (BUCoeff Q e o A B h) c p a n ∧ "
                      "BKAt Q e o G n p v ∧ " + bound, stmt)
        self.assertIn("Within Q e o b c → ∃ p a n v x g z, BOrLoss Q e o A B h F G c p a n ∧ "
                      "BKAt Q e o (BODiv Q e o G) n p v ∧ " + bound, stmt)
        self.assertIn("BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v → "
                      "am_mul Q e o k v g", stmt)
        self.assertIn("CountDivision Q e o p n c a → BKAt Q e o (BODiv Q e o G) n p v → "
                      + bound.replace(" ∧ ", " → "), stmt)
        self.assertEqual(stmt.count("BOFades Q e o (BUCoeff Q e o A B h) j ↔"), 2)

    def test_inputs_separate_until_result(self):
        for name, absent in (("bor_direction", ["BOThin", "BOFades", "bor_backward"]),
                             ("bor_criterion", ["BUIndependent", "BUFree", "bor_direction"]),
                             ("bor_bare", ["BOFades", "BOThin", "BUIndependent", "BUFree"])):
            graph = points.lock.closure(self.data, NS + name)
            self.assertFalse(graph.intersection(NS + n for n in absent))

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
        self.data[NS+"bor_result"][3].remove(NS+"brm_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"brm_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"brm_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
