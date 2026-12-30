"""Check prime intersections, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_intersection as audit
from check_intersection import BRANCH, NS, points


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
        self.data[NS+"bic_result"][3].remove(NS+"bsx_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bsx_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bsx_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BIc" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_product(self):
        self.assertIn("CountPrime Q e o p → ¬ CountDvd Q e o p t → ¬ CountDvd Q e o p d → "
                      "am_mul Q e o p d v → R k v", self.statement("Prime", "def BIcProduct"))

    def test_compensation(self):
        body = self.statement("Pair", "theorem bic_pair")
        self.assertIn("BIcJoint Q e o A B h i r q C F ∧ BIcJoint Q e o A B h j r q H' I", body)
        self.assertIn("∀ a u p, BIcProduct Q e o r a u → CountPrime Q e o p → CountDvd Q e o p u", body)
        self.assertIn("IntrinsicSum Q d l c", body)
        self.assertIn("(BCuTrace Q e o A B l R p v ↔ BCuTrace Q e o A B k S p v) ∧ "
                      "(BCuTrace Q e o A B k S p v ↔ BUCoeff Q e o A B h p v)", body)

    def test_square_correction(self):
        body = self.statement("Corners", "def BIcJoint")
        self.assertIn("∃ a, BCuTrace Q e o A B l R p a ∧ BUCoeff Q e o A B h p a ∧ "
                      "∀ m u v j H I n x z, am_mul Q e o p p m", body)
        self.assertIn("BKAt Q e o H n p y ∧ BKAt Q e o H n m g ∧ am_mul Q e o a y r ∧ "
                      "am_mul Q e o p g s ∧ IntrinsicSum Q z s r", body)
        for u, row in (("u", "H"), ("v", "I")):
            self.assertIn(f"BORepeat Q e o (BFsKeep Q o (CountDvd Q e o {u}) (BUCoeff Q e o A B h)) j {row}", body)

    def test_prefix(self):
        body = self.statement("Scale", "theorem bic_scale")
        self.assertIn("Within Q e o n m → BOTotal Q e o G n z → BEBox Q e o k r n z", body)
        self.assertIn("rpow_at Q e o s j x → rpow_at Q e o d j y → am_mul Q e o x k a → "
                      "am_mul Q e o y r b → am_mul Q e o u m c", body)
        self.assertIn("Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z", body)

    def test_unconditional(self):
        body = self.statement("Band", "theorem bic_band")
        for token in ("BOFades", "BUFree", "BUIndependent", "BOThin", "BIcRest", "early"):
            self.assertNotIn(token, body)
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ m", body)
        self.assertIn("∃ j u x y v, BIcProduct Q e o t j u", body)
        self.assertIn("∀ j u x y v c H n z, BIcProduct Q e o t j u", body)
        self.assertIn("am_mul Q e o x m v → Within Q e o v y → am_mul Q e o u m c", body)
        self.assertIn("Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z", body)

    def test_one_remainder_per_endpoint(self):
        body = self.statement("Parts", "def BIcRest")
        self.assertIn("∀ k l, rc_count Q e o k → ¬ SameRow Q k o → rc_count Q e o l → "
                      "∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → "
                      "∃ j u I y, BIcProduct Q e o t j u ∧ Within Q e o l j ∧ Within Q e o u n", body)
        self.assertIn("BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) "
                      "(BUCoeff Q e o A B h)) i I ∧ BOTotal Q e o I n y ∧ BEBox Q e o k e n y", body)
        self.assertIn("BOThin Q e o G ↔ BIcRest Q e o A B h i t", self.statement("Recover", "theorem bic_recover"))

    def test_result(self):
        body = self.statement("Return", "def BIcResult")
        self.assertIn("∀ A B, Whole Q e o A → Whole Q e o B → ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o", body)
        self.assertIn("∀ t, rc_count Q e o t → ¬ SameRow Q t o → BMvGap Q e o A B h d s t → "
                      "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G", body)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BIcRest Q e o A B h i t", body)


if __name__ == "__main__":
    unittest.main()
