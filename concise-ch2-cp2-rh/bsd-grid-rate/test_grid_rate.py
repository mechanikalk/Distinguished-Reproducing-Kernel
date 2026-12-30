"""Check grid counts and signed double totals, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_grid_rate as audit
from check_grid_rate import BRANCH, NS, points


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
        self.data[NS+"bge_result"][3].remove(NS+"bhs_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bhs_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bhs_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BGe" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())


    def test_actual_residual(self):
        s = self.statement("Base", "def BGeResidual ")
        self.assertIn("F n x → R n y → am_mul Q e o b x z → IntrinsicSum Q y a z", s)
        s = self.statement("Base", "def BGeRate ")
        self.assertIn("BOData Q e o R ∧ BOThin Q e o R ∧ BGeResidual Q e o a b F R", s)
        s = self.statement("Walk", "def BGeRead ")
        self.assertIn("BGeRate Q e o a b (BODiv Q e o (BFsKeep Q o C F))", s)

    def test_same_count_and_pass(self):
        s = self.statement("Single", "theorem bge_exact ")
        for part in ("BORepeat Q e o (BUCoeff Q e o A B h) i G", "IntrinsicSum Q i e j",
                     "IntrinsicSum Q d e p", "rpow_at Q e o p j v", "rpow_at Q e o d i y",
                     "am_mul Q e o N y u",
                     "BGeRead Q e o (BFsInside Q e o p) G v u ↔ BUCount Q e o A B p N"):
            self.assertIn(part, s)

    def test_fresh_prime(self):
        s = self.statement("Fresh", "def BGeGain ")
        self.assertIn("rpow_at Q e o p i x ∧ rpow_at Q e o d i y", s)
        self.assertIn("am_mul Q e o a x v ∧ am_mul Q e o b y u", s)
        self.assertIn("CountDvd Q e o p h → BGeRead Q e o (BFsInside Q e o q) G v u", s)
        self.assertIn("am_mul Q e o v p r → am_mul Q e o N u s → BGeRead Q e o (BFsInside Q e o q) G r s", s)
        self.assertIn("¬ CountDvd Q e o p t", self.statement("Fresh", "theorem bge_fresh "))

    def test_rate_alone(self):
        s = self.statement("Pick", "theorem bge_points ")
        self.assertNotIn("BCeTrial", s)
        self.assertIn("(∀ x y, F x y → BUPoint Q e o A B x y) ↔ BGeRead", s)
        s = self.statement("Origin", "theorem bge_origin ")
        self.assertIn("∀ C, ¬ BCeTrial Q e o A o e C (BVOne Q o)", s)
        self.assertIn("∀ v u c, BGeTerms Q e o A o p o e (BVOne Q o) v u c → BGeRead", s)
        self.assertIn("∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h", s)

    def test_same_trial(self):
        s = self.statement("Terms", "def BGeTerms ")
        self.assertIn("BARead Q e o A B p F a s ∧ IntrinsicSum Q a j x ∧ IntrinsicSum Q x e d", s)
        self.assertIn("am_mul Q e o d y u ∧ IntrinsicSum Q v c o", s)
        s = self.statement("Rank", "theorem bge_rank ")
        self.assertIn("BUIndependent Q e o A B j ↔ ∃ C F r p v u c, BCeTrial Q e o A B j C F", s)
        self.assertIn("BGeTerms Q e o A B p i j F v u c ∧ BGeRead Q e o (BFsInside Q e o p) G v u", s)
        self.assertNotIn("BOFades", s)
        self.assertNotIn("BVPick", s)

    def test_both_contributions(self):
        for file, key in (("Joint", "theorem bge_joint "), ("Return", "def BGeResult ")):
            s = self.statement(file, key)
            yes = "BVPick Q e o A B j C F"
            inside = "BGeRead Q e o (BFsInside Q e o p) G v u"
            rest = "BGeRead Q e o (fun n => ¬ BFsInside Q e o p n) G c u"
            fade = "BOFades Q e o (BUCoeff Q e o A B h) j"
            self.assertIn(f"({yes} ↔ {inside}) ∧ ({yes} → ({fade} ↔ {rest})) ∧ ({rest} → ({fade} ↔ {yes}))", s)

    def test_support_before_equation(self):
        s = self.statement("Supply", "theorem bge_every ")
        self.assertIn("∃ t m v, rc_count Q e o t", s)
        self.assertIn("am_mul Q e o k m v ∧ Within Q e o v t ∧ ∀ A B h,", s)
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BGePair Q e o t m G", s)
        s = self.statement("Pair", "def BGePair ")
        self.assertIn("am_mul Q e o t a v ∧ am_mul Q e o m b u", s)
        self.assertIn("BGeRead Q e o (BFsInside Q e o t) G a b ∧ BGeRead Q e o (BFsInside Q e o t) (BODiv Q e o G) v u", s)

    def test_same_endpoint(self):
        s = self.statement("Measure", "theorem bge_measure ")
        self.assertIn("BOTotal Q e o V n x → BOTotal Q e o (BAOnes Q e) n y → BOTotal Q e o R n z", s)
        self.assertIn("am_mul Q e o b x u → am_mul Q e o a y v → IntrinsicSum Q z v u", s)


if __name__ == "__main__":
    unittest.main()
