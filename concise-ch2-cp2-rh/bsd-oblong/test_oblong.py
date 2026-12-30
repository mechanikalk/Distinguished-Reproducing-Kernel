"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_oblong as audit
from check_oblong import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BOb" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bob_result")[0]

    def test_same_layer(self):
        stmt = self.statement()
        self.assertIn("∀ A B, Whole Q e o A → Whole Q e o B → "
                      "∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → "
                      "∃ r, IntrinsicSum Q e e r ∧ CountPrime Q e o r ∧ CountDvd Q e o r h ∧", stmt)
        self.assertIn("BUClaim Q e o A B h ↔ ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → "
                      "∀ c z, BObEdge Q e o G r c z → "
                      "((∃ j C y, BUChain Q e o A B j C ∧ IntrinsicSum Q r j y ∧ "
                      "am_mul Q e o c y z) ↔ BObSmall Q e o G)", stmt)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BObSmall Q e o G", stmt)
        self.assertIn("∀ c z, BObEdge Q e o G r c z → "
                      "(∃ y, IntrinsicSum Q r i y ∧ am_mul Q e o c y z) ∧ "
                      "(BUIndependent Q e o A B i ↔ ∃ j C y, BUChain Q e o A B j C ∧ "
                      "IntrinsicSum Q r j y ∧ am_mul Q e o c y z)", stmt)

    def test_finite_recovery(self):
        stmt = self.statement()
        self.assertIn("BObMatch Q e o G H n ↔ ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → "
                      "Within Q e o i n → G i u → H i v → SameRow Q u v", stmt)
        self.assertIn("∀ p, CountPrime Q e o p → (BObMatch Q e o G H p ↔ SameRow Q i j)", stmt)
        self.assertIn("∀ a b, BObEdge Q e o G r a b → SameRow Q c a ∧ SameRow Q z b", stmt)

    def test_signed_difference(self):
        src = self.source("Base")
        self.assertIn("BOTotal Q e o (BODiv Q e o G) n u ∧ BOScan Q e o (BKAt Q e o G n) o r v ∧ "
                      "IntrinsicSum Q v z u", src)
        self.assertIn("BObRead Q e o G r x ∧ BObRead Q e o G s y ∧ "
                      "am_mul Q e o T x a ∧ am_mul Q e o R y b ∧ IntrinsicSum Q a z b", src)
        self.assertIn("am_mul Q e o k z u → am_mul Q e o r r R → "
                      "am_mul Q e o c R b → Box Q e o u b", src)
        for dependency in ("BUIndependent", "BUChain", "BUFree", "BOFades", "BOThin", "BORepeat"):
            self.assertNotIn(dependency, src)

    def test_finite_diagnostics(self):
        from runpy import run_path
        verify = run_path(str(audit.HERE / "readings.py"))["verify"]
        self.assertEqual(verify(), dict(layers=32, edges=960, weights=496, exact=79,
                                        positive=415, negative=466))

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
        self.data[NS+"bob_result"][3].remove(NS+"broot_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"broot_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"broot_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
