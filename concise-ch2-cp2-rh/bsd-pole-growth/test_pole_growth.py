"""Check effect of aggregate pole count and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_pole_growth as audit
from check_pole_growth import BRANCH, NS, points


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
        self.data[NS+"bhw_result"][3].remove(NS+"bzk_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bzk_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bzk_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_pole_growth import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.supplier.supplier.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows} | {"bzk_rank", "bhw_peaks", "bhw_high"}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_same_reading(self):
        from review_pole_growth import bodies
        terms = bodies({"BHwGap", "BHwMax", "BHwLoss", "BHwCut", "BHwResult"})
        self.assertIn("∀ s, rc_count Q e o s → BHwFits Q e o A B p s → Within Q e o s r", terms["BHwMax"])
        for name in ("BHwCut", "BHwLoss"):
            self.assertIn("BPgPrime Q e o h p ∧ ∃ r, BHwMax Q e o A B p r", terms[name])
        self.assertIn("BCeTotal Q e o A B h d r l", terms["BHwLoss"])
        self.assertIn("BARead Q e o A B p (BCeGate Q e o d r) a s", terms["BHwCut"])
        self.assertIn("IntrinsicSum Q p i t ∧ IntrinsicSum Q a z t", terms["BHwCut"])
        gap = terms["BHwGap"]
        self.assertLess(gap.index("∃ b"), gap.index("∀ i G"))
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G", gap)
        self.assertIn("BHwCut Q e o A B h d i G", gap)
        self.assertIn("IntrinsicSum Q x v z → Smaller Q e o z y", gap)
        self.assertIn("BOAgree Q e o G H ∧ ¬ BUIndependent Q e o A B e", terms["BHwResult"])

    def test_same_products(self):
        from review_pole_growth import bodies
        types = bodies({"bhw_cross", "bhw_product", "bhw_factors"}, theorems=True)
        both = types["bhw_product"]
        for pair in ("k y", "q v"):
            self.assertIn(f"G {pair} ∧ BHwCut Q e o A B h d i G {pair}", both)
        self.assertIn("¬ am_mul Q e o z y v", both)
        self.assertIn("IntrinsicSum Q v u t", types["bhw_cross"])
        self.assertIn("BBFactors Q e o (BHwCut Q e o A B h d i G) ↔ ¬ BUIndependent", types["bhw_factors"])

    def test_conditional_clauses(self):
        from review_pole_growth import bodies
        types = bodies({"bhw_high", "bhw_peaks", "bhw_rank", "bhw_rigid"}, theorems=True)
        self.assertIn("(thin : BOThin Q e o (BODiv Q e o G))", types["bhw_high"])
        self.assertIn("(fade : BOFades Q e o (BUCoeff Q e o A B h) l)", types["bhw_peaks"])
        self.assertIn("BUIndependent Q e o A B e ↔ BHwGap Q e o A B h d", types["bhw_rank"])
        self.assertIn("SameRow Q i j ∧ BOAgree", types["bhw_rigid"])
        self.assertIn("BOAgree Q e o G H ∧ ¬ BUIndependent Q e o A B e", types["bhw_rigid"])

    def test_result_conjunctions(self):
        from review_pole_growth import bodies
        names = {n[len(NS):] for n, row in self.data.items() if n.startswith(NS)
                 and row[1] == "definition" and NS + "BUBSD" in row[3]}
        self.assertEqual(len(names), 13)
        for name, statement in bodies(names).items():
            with self.subTest(declaration=name):
                self.assertEqual(len(re.findall(r"\bBUBSD\b", statement)), 1)
                self.assertIn("BUBSD Q e o ↔ ∀ A B", statement)

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))


class FiniteReadings(unittest.TestCase):
    def test_pole(self):
        run_path(str(audit.HERE / "readings.py"))["check"](-1, 1)

    def test_control(self):
        run_path(str(audit.HERE / "readings.py"))["check"](2, -1)


if __name__ == "__main__":
    unittest.main()
