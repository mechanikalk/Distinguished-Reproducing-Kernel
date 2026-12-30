"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_magnitude as audit
from check_magnitude import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BMag" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bmag_result")[0]

    def test_unchanged_family(self):
        stmt = self.statement()
        self.assertIn("BLfResult Q e o K L ∧ ∀ A B, Whole Q e o A → Whole Q e o B → "
                      "∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →", stmt)
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → "
                      "BWnShift Q e o (BSmSize Q e o G) ∧ BCrSmall Q e o (BSmSize Q e o G)", stmt)
        self.assertNotIn("BUIndependent", stmt)
        self.assertNotIn("BUBSD", stmt)

    def test_matching_live_and_blank_parts(self):
        stmt = self.source("Unique").split("def BMagPair")[1].split("theorem bmag_common")[0]
        self.assertIn("am_mul Q e o n d m ∧ ∃ c, rc_count Q e o c ∧ am_mul Q e o c d n", stmt)
        self.assertIn("CountDvd Q e o p c → F p x → ¬ SameRow Q x o", stmt)
        self.assertIn("CountDvd Q e o p d → F p x → SameRow Q x o", stmt)
        self.assertIn("SameRow Q a b) : SameRow Q x y", self.source("Unique"))

    def test_one_scale_all_clearings(self):
        self.assertIn("∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ "
                      "BMagCover Q e o s (BSmSize Q e o (BUCoeff Q e o A B h))", self.source("Cover"))
        rule = self.source("Bounds").split("def BMagCover")[1]
        self.assertIn("∀ x i m l r u v, rc_count Q e o x → ¬ SameRow Q x o → "
                      "am_mul Q e o s x i → am_mul Q e o i i m → rc_count Q e o l → "
                      "BACovers Q e o m l → am_mul Q e o s l r →", rule)
        self.assertIn("BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u → "
                      "BOScan Q e o (BNpPart Q e o G r) o m v → Within Q e o u v", rule)

    def test_same_stage_before_clearing(self):
        stage = self.source("Stage").split("def BMagStage")[1].split("theorem bmag_start")[0]
        self.assertLess(stage.index("∃ x i m,"), stage.index("∀ l r u v,"))
        self.assertIn("BMagLead Q e o q c j l u v", stage)
        self.assertIn("am_mul Q e o q s g) (qg : am_mul Q e o q g k)", self.source("Obstruction"))

    def test_signs_use_same_endpoint_and_scale(self):
        stmt = self.statement()
        row = "(BUCoeff Q e o A B h)"
        absolute = f"(BSmSize Q e o {row})"
        self.assertIn(f"(¬ BSzFlat Q e o {absolute}) ∧ (¬ BOThin Q e o {absolute}) ∧ "
                      f"(BOThin Q e o {row} →", stmt)
        self.assertIn(f"BOTotal Q e o (fun i z => BNpPart Q e o {row} i i z) n u → "
                      f"BOTotal Q e o (fun i z => BNpPart Q e o (BNpFlip Q o {row}) i i z) n v → "
                      "am_mul Q e o k u x → am_mul Q e o k v y → am_mul Q e o n n r → "
                      "Box Q e o x r ∨ Box Q e o y r", stmt)

    def test_finite_diagnostics(self):
        from runpy import run_path
        checks = run_path(str(audit.HERE / "readings.py"))
        measure, charge, scans = checks["measure"], checks["charge"], checks["scans"]
        self.assertEqual(measure(-1, 0), (6, 132, 3325, 666280, 663848, 2432))
        self.assertEqual(measure(-1, 1), (138, 304, 5587, 1130384, 1123728, 6656))
        row = scans["layers"](-1, 0)[0]
        self.assertEqual(charge(row, 7), (1, 7, 49))
        self.assertEqual(charge(row, 7*13), (13, 7, 637))
        self.assertEqual(row[637], -42)
        self.assertEqual(charge(row, 25), (25, 1, 25))
        self.assertEqual(row[25], -1)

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
        self.data[NS+"bmag_result"][3].remove(NS+"blf_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"blf_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"blf_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
