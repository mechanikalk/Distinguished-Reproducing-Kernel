"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_moving_prime as audit
from check_moving_prime import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BMv" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bmv_result")[0]

    def test_one_saving_for_all_depths(self):
        stmt = self.statement()
        self.assertLess(stmt.index("∀ h,"), stmt.index("∃ d s t,"))
        self.assertLess(stmt.index("BMvGap Q e o A B h d s t"), stmt.index("∀ i G k r"))
        self.assertIn("IntrinsicSum Q d e s ∧ rc_count Q e o t ∧ ¬ SameRow Q t o", stmt)
        self.assertIn("Smaller Q e o m n → BOTotal Q e o G m u → BEBox Q e o k r m u", stmt)
        self.assertIn("BOTotal Q e o G n x → BOTotal Q e o H n y → IntrinsicSum Q y z x → "
                      "BEBox Q e o j l n z", stmt)

    def test_moving_prime_order(self):
        src = self.source("Base")
        one = src.split("def BMvSome")[1].split("def BMvAll")[0]
        self.assertIn("∀ b, rc_count Q e o b → ∃ m, rc_count Q e o m ∧ ∀ n,", one)
        self.assertIn("Within Q e o m n → BMvPick Q e o A B h i t b k n", one)
        all_primes = src.split("def BMvAll")[1].split("theorem bmv_gap")[0]
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ p g H n x,", all_primes)
        self.assertIn("∀ c, am_mul Q e o p b c → Within Q e o c n", all_primes)
        for test in ("BMvSome Q e o A B h i t", "BMvAll Q e o A B h i"):
            self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ " + test, self.statement())

    def test_both_strides_fixed(self):
        src = self.source("Cells")
        self.assertIn("BARead Q e o A B p F c r ∧ IntrinsicSum Q c i d ∧ IntrinsicSum Q d a p", src)
        self.assertIn("BOTotal Q e o G n x ∧ BKAt Q e o G n p y ∧ "
                      "BKAt Q e o (BKStride Q e o G p) n p z ∧ BEEq Q e o p a x y z u", src)
        self.assertIn("BMvRead Q e o A B p i F G n u ↔ BOTotal Q e o H n u", self.statement())
        self.assertIn("BMvRead Q e o A B p i I G p u ↔ SameRow Q c b", self.statement())

    def test_same_run(self):
        src = self.source("Meet").split("theorem bmv_meet")[0]
        self.assertLess(src.index("∀ n,"), src.index("∃ p C F G x q,"))
        self.assertIn("am_mul Q e o p p q ∧ Within Q e o q n ∧ BPySteps Q e o A B h p i C F G ∧ "
                      "BMvRead Q e o A B p i F G n x ∧ BEBox Q e o k e n x", src)
        self.assertIn("BMvMeet Q e o A B h i t ↔ BUIndependent Q e o A B i ∧ "
                      "BOFades Q e o (BUCoeff Q e o A B h) i", self.statement())
        self.assertIn("BMvMeet Q e o A B h o t ↔ BOFades Q e o (BUCoeff Q e o A B h) o", self.statement())

    def test_pair_readings_exist(self):
        src = self.source("Pair").split("theorem bmv_pair_read")[0]
        self.assertIn("BUFree Q e o o B (fun _ => False) x", src)
        self.assertIn("¬ BUFree Q e o o B (fun _ => False) a", src)
        self.assertIn("SameRow Q b c ∧ ¬ SameRow Q r v", src)
        self.assertIn("(∃ u, BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) x y) G n u) ∧", src)
        self.assertIn("G n u ↔ BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) a o) G n u", src)

    def test_finite_diagnostics(self):
        examples = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(examples["check"](), 5958000)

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
        self.data[NS+"bmv_result"][3].remove(NS+"bpg_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bpg_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bpg_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
