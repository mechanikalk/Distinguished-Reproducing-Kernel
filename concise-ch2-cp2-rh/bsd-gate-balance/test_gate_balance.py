"""Check the complementary totals, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_gate_balance as audit
from check_gate_balance import BRANCH, NS, points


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
        self.assertTrue(audit.ROUTES)
        self.assertTrue(audit.STATEMENTS)
        self.assertTrue(audit.INDEPENDENT)
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_measurements_do_not_use_the_conclusion(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, forbidden in audit.INDEPENDENT.items():
            for bad in forbidden:
                with self.subTest(name=name, bad=bad):
                    key = NS + name
                    dep = bad if "." in bad else NS + bad
                    self.assertNotIn(dep, scopes[key])
                    scopes[key].add(dep)
                    try:
                        with self.assertRaisesRegex(ValueError, "Dependent measurements in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        scopes[key].remove(dep)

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
        self.data[NS+"bgb_result"][3].remove(NS+"bge_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bge_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bge_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BGb" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_fixed_precision_at_every_late_endpoint(self):
        s = self.statement("Base", "def BGbEight ")
        self.assertIn("IntrinsicSum Q e e a ∧ IntrinsicSum Q a a b ∧ IntrinsicSum Q b b m", s)
        s = self.statement("Base", "def BGbCheck ")
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ n x t a z r s,", s)
        self.assertIn("Within Q e o b n → BOTotal Q e o F n x → BOTotal Q e o (BAOnes Q e) n t", s)
        self.assertIn("am_mul Q e o u x a → am_mul Q e o v t z → IntrinsicSum Q a z r → "
                      "am_mul Q e o m r s → Box Q e o s t", s)

    def test_split_before_divisor_pass(self):
        s = self.statement("Base", "def BGbAt ")
        self.assertIn("BARead Q e o A B p F a s ∧ IntrinsicSum Q a e d ∧ IntrinsicSum Q d k b", s)
        self.assertIn("IntrinsicSum Q l e p ∧ rpow_at Q e o l i y ∧ rpow_at Q e o p j v ∧ "
                      "am_mul Q e o b y u ∧ BGbCheck Q e o m v u "
                      "(BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))", s)
        for name in ("BUCount", "BGbSplit", "BUPoint", "BUIndependent", "BOFades", "BCeTrial"):
            self.assertNotIn(name, s)

    def test_no_list_in_growth_criterion(self):
        s = self.statement("Collapse", "theorem bgb_solo ")
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ↔ ∀ p N, CountPrime Q e o p → "
                      "¬ CountDvd Q e o p h → BUCount Q e o A B p N →", s)
        self.assertIn("am_mul Q e o N y u ∧ BGbCheck Q e o m v u", s)
        for name in ("BCeTrial", "BCeList", "BUIndependent", "BUPoint", "BGbAt"):
            self.assertNotIn(name, s)

    def test_removing_actual_marks_needs_no_fade(self):
        s = self.statement("Collapse", "theorem bgb_collapse ")
        self.assertIn("F x y → BUPoint Q e o A B x y", s)
        self.assertIn("BGbAt Q e o A B i j m k p F G ↔", s)
        for name in ("BOFades", "BUFree", "BUIndependent", "BVPick"):
            self.assertNotIn(name, s)
        result = s.split("↔")[1].split()
        self.assertNotIn("F", result)
        self.assertNotIn("k", result)

    def test_trial_after_prime_bound(self):
        s = self.statement("Joint", "theorem bgb_joint ")
        self.assertIn("∀ t, rc_count Q e o t → ∃ p r C F,", s)
        self.assertIn("BCeTrial Q e o A B k C F ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧ "
                      "BGbAt Q e o A B i j m k p F G", s)
        self.assertTrue(s.endswith("↔ BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j"))

    def test_bounded_varying_guesses(self):
        s = self.statement("Select", "def BGbRange ")
        self.assertIn("∀ t, rc_count Q e o t → ∃ p k,", s)
        self.assertIn("Within Q e o a k ∧ Within Q e o k b ∧ BGbAt Q e o A B i j m k p "
                      "(BCeGate Q e o n r) G", s)
        s = self.statement("Range", "theorem bgb_range ")
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ∧ Within Q e o a l ∧ Within Q e o l b", s)

    def test_first_direction_is_separate(self):
        s = self.statement("Rank", "theorem bgb_rank ")
        self.assertIn("BGbRange Q e o A B h n r i j m e b G", s)
        self.assertTrue(s.endswith("∧ BUIndependent Q e o A B e"))
        s = self.statement("Rank", "theorem bgb_zero ")
        self.assertIn("∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r → "
                      "BGbTail Q e o A B h n r i j m o G", s)
        self.assertTrue(s.endswith("∧ ¬ BUIndependent Q e o A B e"))


if __name__ == "__main__":
    unittest.main()
