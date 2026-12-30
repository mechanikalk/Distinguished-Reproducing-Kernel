"""Check comparisons with the earlier span, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_span as audit
from check_span import BRANCH, NS, points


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
        self.data[NS+"bsx_result"][3].remove(NS+"bpt_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bpt_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bpt_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BSx" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_exclusion_without_prior_history(self):
        for file, key in (("Keep", "bsx_self"), ("Keep", "bsx_exclude"), ("Sample", "bsx_free")):
            stmt = self.statement(file, "theorem " + key)
            for forbidden in ("BVPick", "BVList", "BVFresh", "BUPoint", "BUClosed", "BUCoeff", "BORepeat"):
                self.assertNotIn(forbidden, stmt)

    def test_keep(self):
        body = self.statement("Keep", "def BSxKeep")
        self.assertIn("BPtSeen Q e o A B h j F G x y ∧ ∀ a b, C a → "
                      "BPtSeen Q e o A B h j F G a b → "
                      "BPtSeen Q e o A B h j (BVInsert Q F a b) H x y", body)
        self.assertNotIn("¬ C x", body)

    def test_pair(self):
        body = self.statement("Pair", "def BSxPair")
        self.assertIn("BUSpan Q e o A B C u x ∧ BSxKeep Q e o A B h j C F G H x a ∧ "
                      "BSxKeep Q e o A B h j (BUSpan Q e o A B C x) F G H u y ∧ "
                      "BPtSeen Q e o A B h j (BVInsert Q F u y) H x a", body)
        self.assertNotIn("¬", body)

    def test_growth(self):
        body = self.statement("Growth", "def BSxSmall")
        self.assertIn("∀ k, rc_count Q e o k → ¬ SameRow Q k o → "
                      "∃ b, rc_count Q e o b ∧ ∀ m t, rc_count Q e o m → rc_count Q e o t → "
                      "∃ x a z, BSxPair Q e o A B h j C F G H u y x a ∧ "
                      "IntrinsicSum Q a z o ∧ ∀ c,", body)
        self.assertIn("BPtMark Q e o A B h (BVInsert Q F u y) H x a z c p v n d d ∧ "
                      "am_mul Q e o j d r ∧ Within Q e o p r ∧ BKAt Q e o H n p s ∧ "
                      "am_mul Q e o d s q ∧ am_mul Q e o k q g ∧ am_mul Q e o n n f ∧ "
                      "Box Q e o g f", body)

    def test_overlap(self):
        body = self.statement("Inside", "theorem bsx_overlap")
        self.assertIn("IntrinsicSum Q r₁ e i ∧ BVPick Q e o A B r₁ I S₁", body)
        self.assertIn("¬ BUSpan Q e o A B I u x ∧ (∀ z, C z ↔ BUSpan Q e o A B I x z) ∧ "
                      "(∀ z b, F z b ↔ BVInsert Q S₁ x a z b)", body)
        self.assertIn("BSxStep Q e o A B h j I F G H u y ∧ ¬ BSxStep Q e o A B h j C F G H u y", body)
        self.assertIn("C u ∧ BPtSeen Q e o A B h j F G u y ∧ (∀ x, BUSpan Q e o A B I u x → C x)", body)
        self.assertIn("BSxKeep Q e o A B h j I F G H u y ∧ ¬ BSxKeep Q e o A B h j C F G H u y", body)
        self.assertIn("¬ BUFree Q e o A B C u ∧ ¬ BSxSmall Q e o A B h j C F G H u y", body)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) l ↔ BSxSmall Q e o A B h j I F G H u y", body)

    def test_one_ordinate(self):
        body = self.statement("Transfer", "theorem bsx_transfer")
        self.assertIn("∃ m r s i E b, am_mul Q e o j k m ∧ am_mul Q e o j m r ∧ "
                      "am_mul Q e o j j s ∧ am_mul Q e o s r i ∧ am_mul Q e o i j E ∧ "
                      "rc_count Q e o b ∧ ∀ c,", body)
        self.assertIn("∃ u y t, BOTotal Q e o H c u ∧ am_mul Q e o m u y ∧ am_mul Q e o c c t", body)
        self.assertEqual(body.count("BPtGap Q e o A B h F H c p a n d"), 2)
        self.assertEqual(body.count("BKAt Q e o H n p v"), 2)
        self.assertIn("Box Q e o y t) ∧ (Box Q e o y t → ∀ F", body)
        self.assertNotIn("BOFades", body)
        self.assertNotIn("BUFree", body)

    def test_cube_cutoff(self):
        for file, key in (("Omit", "theorem bsx_omit"), ("Return", "def BSxResult")):
            body = self.statement(file, key)
            self.assertIn("∃ b, rc_count Q e o b ∧ ∀ p g H q t, CountPrime Q e o p → "
                          "¬ CountDvd Q e o p h → Within Q e o b p → am_mul Q e o p h g → "
                          "BORepeat Q e o (BUCoeff Q e o A B g) i H → "
                          "am_mul Q e o p p q → am_mul Q e o q p t", body)
            self.assertIn("Within Q e o n t → BOTotal Q e o G n x → BOTotal Q e o H n y → "
                          "IntrinsicSum Q y z x", body)
            self.assertIn("IntrinsicSum Q z s r ∧ BEBox Q e o k e n s", body)
            self.assertIn("BOTotal Q e o G c X' ∧ am_mul Q e o p X' Y' ∧ am_mul Q e o a Y' Z' ∧ "
                          "IntrinsicSum Q z L' Z' ∧ BEBox Q e o k e n L'", body)
            self.assertIn("SameRow Q N R → BEBox Q e o k e n z", body)
        self.assertNotIn("BOFades", self.statement("Omit", "theorem bsx_omit"))

    def test_joint(self):
        for file, name in (("Joint", "theorem bsx_joint"), ("Return", "def BSxResult")):
            body = self.statement(file, name)
            for depth in ("i G", "l H"):
                self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) " + depth, body)
            self.assertIn("(BUIndependent Q e o A B l ∧ BOFades Q e o (BUCoeff Q e o A B h) l) ↔ "
                          "∃ C F u y, BVPick Q e o A B i C F ∧ BSxSmall Q e o A B h j C F G H u y ∧ "
                          "∀ t, BUSpan Q e o A B C u t → ¬ C t → "
                          "∃ v b, BUSpan Q e o A B C t v ∧ BSxSmall Q e o A B h j C F G H v b", body)


if __name__ == "__main__":
    unittest.main(verbosity=2)
