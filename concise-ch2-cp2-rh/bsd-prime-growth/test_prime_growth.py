"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest
from runpy import run_path

import check_prime_growth as audit
from check_prime_growth import BRANCH, NS, points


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
        return " ".join((audit.HERE / ("BPg" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem bpg_result")[0]

    def test_uniform_growth(self):
        stmt = self.statement()
        self.assertLess(stmt.index("∀ t k,"), stmt.index("∃ b,"))
        self.assertLess(stmt.index("∃ b,"), stmt.index("∀ n x u v,"))
        self.assertLess(stmt.index("∀ n x u v,"), stmt.index("∀ A B,"))
        self.assertIn("am_mul Q e o n n u → am_mul Q e o k u v → Within Q e o v x", stmt)

    def test_no_free_remainder(self):
        stmt = self.statement()
        self.assertIn("BOAgree Q e o (BPgRest Q e o t G) (BPgRest Q e o t H) ↔ "
                      "SameRow Q i j ∧ BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g)", stmt)
        self.assertIn("BORepeat Q e o (BUCoeff Q e o E J g) j H", stmt)
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G", stmt)

    def test_same_exclusion(self):
        stmt = self.statement()
        self.assertIn("BPgRest Q e o t G n u → BPgRest Q e o t H n v → "
                      "BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a → am_mul Q e o j a c", stmt)
        self.assertIn("IntrinsicSum Q x c d ∧ IntrinsicSum Q d v s ∧ IntrinsicSum Q y u s", stmt)

    def test_marks_and_jumps(self):
        stmt = self.statement()
        self.assertIn("BVTally Q e o A B p F a ∧ BVTally Q e o A B p I b", stmt)
        self.assertIn("BGdJump Q e o (BOTotal Q e o G) p x ∧ BGdJump Q e o (BOTotal Q e o H) p y", stmt)
        self.assertIn("IntrinsicSum Q b j a ∧ IntrinsicSum Q x j y", stmt)

    def test_fading_hypotheses(self):
        stmt = self.statement()
        self.assertIn("IntrinsicSum Q i e l → IntrinsicSum Q l j m → ¬ SameRow Q j o → "
                      "BOFades Q e o (BUCoeff Q e o A B h) l → BOFades Q e o (BUCoeff Q e o A B h) m", stmt)
        self.assertIn("BPgRest Q e o t G n r → BPgRest Q e o t H n s", stmt)
        self.assertIn("IntrinsicSum Q s z p → Within Q e o p r", stmt)

    def test_finite_diagnostics(self):
        examples = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(examples["check"](), 336336)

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
        self.data[NS+"bpg_result"][3].remove(NS+"bhq_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bhq_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bhq_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
