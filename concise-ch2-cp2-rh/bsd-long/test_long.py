"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_long as audit
from check_long import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BLong" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem blong_result")[0]

    def test_same_layer(self):
        stmt = self.statement()
        self.assertIn("BMagResult Q e o K L ∧ ∀ A B, Whole Q e o A → Whole Q e o B → "
                      "∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → "
                      "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →", stmt)
        self.assertIn("BUIndependent Q e o A B i ↔ ∃ s C H, BVPick Q e o A B s C H ∧ "
                      "BVOutside Q e o (BLongAt Q e o A B H G)", stmt)
        self.assertIn("∀ j, IntrinsicSum Q i e j → ((BOFades Q e o (BUCoeff Q e o A B h) i ∧ "
                      "BOFades Q e o (BUCoeff Q e o A B h) j) ↔ "
                      "BCnAverage Q e o G ∧ BLongShort Q e o G)", stmt)

    def test_common_clearing(self):
        self.assertIn("BLongError Q e o G a r n l t x → BLongError Q e o G a r n q t y → "
                      "am_mul Q e o q x u → am_mul Q e o l y v → SameRow Q u v", self.statement())

    def test_one_cutoff(self):
        stmt = self.statement()
        bound = "∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧ "
        self.assertIn(bound + "∀ a r n l t E s v u,", stmt)
        self.assertIn(bound + "∀ p, CountPrime Q e o p → Within Q e o b p →", stmt)
        self.assertIn("∀ m l, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o p m l → "
                      "rc_count Q e o l → BACovers Q e o r l → "
                      "∃ E J x, BLongError Q e o G p r n l t E ∧ "
                      "BLongError Q e o (BODiv Q e o G) p r n l t J ∧ "
                      "IntrinsicSum Q E x J ∧ ¬ BPEven Q e o p x ∧", stmt)
        self.assertIn("am_mul Q e o k E v → am_mul Q e o k J y → am_mul Q e o l s u → "
                      "Box Q e o v u ∧ Box Q e o y u", stmt)

    def test_local_without_rank(self):
        local = self.source("Mark").split("def BLongAt")[1].split("theorem blong_gap")[0]
        for name in ("BUIndependent", "BVPick", "BOFades", "BOThin", "BORepeat"):
            self.assertNotIn(name, local)
        self.assertIn("BVTally Q e o A B p H N ∧ IntrinsicSum Q c e N", local)
        self.assertIn("BLongError Q e o G p r n l t E", local)
        self.assertIn("IntrinsicSum Q E δ u ∧ BPEven Q e o p δ", local)

    def test_finite_diagnostics(self):
        from runpy import run_path
        verify = run_path(str(audit.HERE / "readings.py"))["verify"]
        self.assertEqual(verify(), dict(squares=372, jumps=120, masked=27, counts=1662))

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
        self.data[NS+"blong_result"][3].remove(NS+"bmag_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bmag_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bmag_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
