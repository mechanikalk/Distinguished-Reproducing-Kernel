"""Check prime recovery, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_prime_recovery as audit
from check_prime_recovery import BRANCH, NS, points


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
        self.data[NS+"bjt_result"][3].remove(NS+"bic_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bic_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bic_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BJt" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_divisor(self):
        body = self.statement("Meet", "def BJtCovers")
        self.assertIn("CountDvd Q e o u v ∧ ∀ p a q, CountPrime Q e o p → CountDvd Q e o p u", body)
        self.assertIn("F p a → ¬ SameRow Q a o → Box Q e o a e → am_mul Q e o p p q → CountDvd Q e o q v", body)
        self.assertIn("∀ n, rc_count Q e o n → BJtCovers Q e o F u n → CountDvd Q e o v n",
                      self.statement("Meet", "def BJtMeet"))

    def test_all_signs(self):
        self.assertIn("((SameRow Q a o ∨ ¬ Box Q e o a e) ∧ SameRow Q d p) ∨ "
                      "(¬ SameRow Q a o ∧ Box Q e o a e ∧ am_mul Q e o p p d)",
                      self.statement("More", "def BJtFactor"))
        self.assertIn("BOFades Q e o G i ↔ BOFades Q e o F i", self.statement("Test", "theorem bjt_test"))
        self.assertIn("am_mul Q e o a x u ∧ am_mul Q e o p y v ∧ IntrinsicSum Q z v u",
                      self.statement("Pass", "theorem bjt_total"))

    def test_single_divisor_for_all_depths(self):
        for file, name in [("Induct", "theorem bjt_induct"), ("Fixed", "theorem bjt_fixed"),
                           ("Return", "def BJtResult")]:
            body = self.statement(file, name)
            self.assertIn("BIcProduct Q e o t j u", body)
            self.assertIn("BJtMeet Q e o (BUCoeff Q e o A B h) u v", body)
            self.assertIn("(∀ i, rc_count Q e o i → (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) "
                          "(BUCoeff Q e o A B h)) i ↔ BOFades Q e o (BUCoeff Q e o A B h) i)) ∧ "
                          "BJtEstimate Q e o d s j v (BUCoeff Q e o A B h)", body)
        self.assertIn("∀ v, BJtMeet Q e o (BUCoeff Q e o A B h) u v →", body)

    def test_same_insertion(self):
        for file, name in [("Pair", "theorem bjt_pair"), ("Return", "def BJtResult")]:
            body = self.statement(file, name)
            self.assertIn("BVPick Q e o A B i C F ∧ BUPoint Q e o A B x y ∧ BUFree Q e o A B C x ∧ "
                          "BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y)", body)
            self.assertIn("IntrinsicSum Q z y o ∧ BCuDouble Q e o A B x z y R S", body)
            self.assertIn("∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G → "
                          "BORepeat Q e o (BUCoeff Q e o A B h) j (BODiv Q e o G)", body)
            self.assertIn("BSgMeet Q e o A B q t C (BODiv Q e o G) x y", body)
            self.assertIn("BPyStep Q e o A B p F G x y", body)
            self.assertIn("CountRead Q e o (BVLeft Q e o A B p R) m c r ∧ "
                          "CountRead Q e o (BVLeft Q e o A B p S) n d s ∧ IntrinsicSum Q d l c", body)
            self.assertIn("∀ a u, BIcProduct Q e o r a u → ∃ v, BJtMeet Q e o (BCuTrace Q e o A B l R) u v ∧ "
                          "BJtMeet Q e o (BCuTrace Q e o A B k S) u v ∧ BJtMeet Q e o (BUCoeff Q e o A B h) u v", body)

    def test_estimate(self):
        body = self.statement("Induct", "def BJtEstimate")
        self.assertIn("rpow_at Q e o s j x → rpow_at Q e o d j y → am_mul Q e o x k a → "
                      "am_mul Q e o y r b → am_mul Q e o v m c → BORepeat Q e o "
                      "(BFsKeep Q o (CountDvd Q e o v) F) i H", body)
        self.assertIn("Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z", body)

    def test_unconditional_band(self):
        body = self.statement("Band", "theorem bjt_band")
        for word in ("BUIndependent", "BUFree", "BOFades", "BOThin", "BJtEstimate"):
            self.assertNotIn(word, body)
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ m,", body)
        self.assertIn("∀ j u v x y a c H n z, BIcProduct Q e o t j u → BJtMeet Q e o (BUCoeff Q e o A B h) u v → "
                      "rpow_at Q e o d j x → rpow_at Q e o s j y → am_mul Q e o x m a → Within Q e o a y → "
                      "am_mul Q e o v m c → BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) "
                      "(BUCoeff Q e o A B h)) i H", body)
        self.assertIn("Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z", body)


if __name__ == "__main__":
    unittest.main(verbosity=2)
