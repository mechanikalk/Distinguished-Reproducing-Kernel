"""Check nested lists, scan rates, unchanged input, dependencies and inherited proof."""
import gzip
import json
import re
import unittest

import check_span_growth as audit
from check_span_growth import BRANCH, NS, points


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
        self.data[NS+"bsr_result"][3].remove(NS+"bsq_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bsq_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bsq_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))

    def test_no_predicted_power_in_lists(self):
        for n in ("BSrMeasure", "BSrWalk", "BSrLevel", "BSrBlocks", "BSrGrid"):
            deps = points.lock.closure(self.data, NS + n)
            self.assertFalse(deps & {audit.POWER, NS + "BUFree", NS + "BORepeat", NS + "BUChain",
                                     NS + "BGeRead", NS + "BOThin", NS + "BUIndependent"})

    def test_two_rates_are_separate(self):
        for n in ("bsr_decide", "bsr_match"):
            row = self.data[NS + n]
            decl = " ".join(re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", row[2]).split())
            self.assertEqual(decl.count("BGeRead Q e o"), 4)
            self.assertEqual(decl.count("BOFades Q e o (BUCoeff Q e o A B h) j"), 1)
            self.assertIn("BGeRead Q e o (BFsInside Q e o t) G p q ∧", decl)
            end = ") ↔ BUIndependent" if n == "bsr_match" else " ↔ SameRow"
            self.assertIn("BGeRead Q e o (fun n => ¬BFsInside Q e o t n) G c q" + end, decl)
        self.assertIn("BUIndependent Q e o A B j ∧ BOFades", decl)
        self.assertEqual(decl.count("BSrMeasure Q e o A B t m a b i C p q c"), 2)

    def test_fixed_period_uses_no_rate_premise(self):
        statement = self.data[NS + "bsr_fixed"][2]
        decl = " ".join(re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", statement).split())
        before, after = decl.split("IntrinsicSum Q l e j → ")
        self.assertNotIn("BGeRead", before)
        self.assertNotIn("BOFades", before)
        self.assertNotIn("BUIndependent", before)
        self.assertIn("IntrinsicSum Q e e m", before)
        self.assertIn("IntrinsicSum Q m e t", before)
        self.assertIn("BSrMeasure Q e o A B t m e e", after)
        self.assertIn("rpow_at Q e o t l v ∧ rpow_at Q e o m l u ∧ IntrinsicSum Q v c o", after)
        self.assertIn("BGeRead Q e o (BFsInside Q e o t) G v u ∧ (BOFades", after)
        self.assertIn("↔ BGeRead Q e o (fun n => ¬BFsInside Q e o t n) G c u", after)


if __name__ == "__main__":
    unittest.main()
