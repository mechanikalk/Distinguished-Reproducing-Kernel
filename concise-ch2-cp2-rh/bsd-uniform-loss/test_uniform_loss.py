"""Check uniform cancellation, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_uniform_loss as audit
from check_uniform_loss import BRANCH, NS, points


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

    def test_no_auxiliary_coefficient_filter(self):
        # Inspect the proofs before packaging the predecessor.
        for name in ("bul_bound", "bul_axis", "bul_test", "bul_band"):
            scope = points.lock.closure(self.data, NS + name)
            for excluded in ("BUIndependent", "BUAdvance", "BUFree", "BUClosed", "BUPoint",
                             "BVPick", "BOThin", "BQtPair",
                             "BJtEstimate", "BJtResult", "BOFades", "BUClaim", "BUBSD"):
                with self.subTest(name=name, excluded=excluded):
                    self.assertNotIn(NS + excluded, scope)

    def test_same_cubic_difference(self):
        error = NS + "BUError"
        left = points.lock.closure(self.data, NS + "BUIndependent")
        right = points.lock.closure(self.data, NS + "BUCoeff") | points.lock.closure(self.data, NS + "BOFades")
        self.assertEqual({n for n in left & right if n.startswith(NS)}, {error})
        for name in ("bul_layer", "bul_axis", "bul_bound", "bul_band", "bul_test"):
            scope = points.lock.closure(self.data, NS + name)
            self.assertTrue({error, NS + "BUHit", NS + "BUCoeff"} <= scope)
        face = points.lock.closure(self.data, NS + "bul_face")
        self.assertTrue({error, NS + "BUHit", NS + "BUPoint", NS + "BQtFace"} <= face)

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
        self.data[NS+"bul_result"][3].remove(NS+"bqt_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bqt_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bqt_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BUl" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_same_equation_and_layer(self):
        s = self.statement("Return", "def BUlResult ")
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G", s)
        self.assertIn("BUlRoot Q e o q n m ∧ G m y ∧ ¬ SameRow Q y o", s)
        self.assertIn("(BSpRough Q e o d G)) o m u → Within Q e o x u", s)
        self.assertNotIn("BOFades", s)
        self.assertNotIn("BOThin", s)

    def test_positive_inputs_recovered_by_divisibility(self):
        s = self.statement("Root", "def BUlRoot ")
        self.assertIn("rpow_at Q e o n q u ∧ CountDvd Q e o m u", s)
        self.assertIn("∀ x y, rc_count Q e o x → ¬ SameRow Q x o → rpow_at Q e o x q y → "
                      "CountDvd Q e o m y → CountDvd Q e o n x", s)

    def test_width_is_fixed(self):
        s = self.statement("Layer", "def BUlWidth ")
        self.assertIn("(SameRow Q i o ∧ IntrinsicSum Q e e q) ∨ (¬ SameRow Q i o ∧ "
                      "∃ r, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e q)", s)

    def test_explicit_cutoff(self):
        s = self.statement("Bound", "def BUlAt ")
        self.assertTrue(s.endswith("∃ b s a x z n r, am_mul Q e o h d b ∧ IntrinsicSum Q b e s ∧ "
                                   "am_mul Q e o d l a ∧ IntrinsicSum Q a a x ∧ am_mul Q e o s x z ∧ "
                                   "rpow_at Q e o z q n ∧ IntrinsicSum Q n n r ∧ am_mul Q e o d r t"))

    def test_all_earlier_layers_and_all_later_endpoints(self):
        s = self.statement("Band", "def BUlBand ")
        self.assertIn("∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j i", s)
        self.assertIn("CountDvd Q e o a d ∧ H a y ∧ Smaller Q e o y o", s)
        self.assertIn("∀ q l, BUlWidth Q e o j q", s)
        self.assertIn("(∃ t, BUlAt Q e o h d q l t) ∧ ∀ t m, BUlAt Q e o h d q l t", s)
        self.assertIn("Within Q e o t m → (∃ u v c, BClLoss Q e o H m u v c) ∧ "
                      "∀ u v c k, BClLoss Q e o H m u v c → am_mul Q e o l m k → Within Q e o k c", s)

    def test_finite_alternative(self):
        s = self.statement("Test", "def BUlTest ")
        self.assertIn("BClLoss Q e o (BUCoeff Q e o A B h) m u v r → Within Q e o d v ∨", s)
        self.assertIn("Within Q e o j t ∧ BUCoeff Q e o A B h j y ∧ Smaller Q e o y o ∧ "
                      "BUlBand Q e o A B h o j", s)

    def test_face_precedes_prime(self):
        s = self.statement("Common", "theorem bul_face ")
        self.assertLess(s.index("∃ R S l k"), s.index("∀ G, BORepeat"))
        self.assertIn("BUlCommon Q e o A B h (BQtFace Q e o A B h j l k x C F G R S)", s)
        common = self.statement("Common", "def BUlCommon ")
        self.assertIn("U' p ∧ BUlBand Q e o A B h i d", common)
        self.assertIn("U' p ∧ am_mul Q e o p p d ∧ BUlBand Q e o A B h J d ∧ ∀ i G", common)
        self.assertEqual(common.count("BOFades"), 1)
        self.assertNotIn("BOFades", common.split("(SameRow Q A o ∨")[1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
