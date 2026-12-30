"""Check effect of moving prime exclusions and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_spacing_density as audit
from check_spacing_density import BRANCH, NS, points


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
        self.data[NS+"bxd_result"][3].remove(NS+"bmc_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bmc_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bmc_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_spacing_density import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_same_reading(self):
        from review_spacing_density import bodies
        terms = bodies({"BXdAll", "BXdSome", "BXdHit", "BXdDense", "BXdResult"})
        every, one = terms["BXdAll"], terms["BXdHit"]
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ n t m x v", every)
        self.assertIn("am_mul Q e o m k x", every)
        self.assertIn("BEBox Q e o x t n v", every)
        for test in (every, one):
            self.assertIn("BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m", test)
            self.assertIn("BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v", test)
        self.assertIn("¬ SameRow Q t e ∧ Within Q e o t n", one)
        self.assertIn("BXdDense Q e o t m", one)
        self.assertIn("BEBox Q e o k e n v", one)
        self.assertIn("IntrinsicSum Q m d t ∧ IntrinsicSum Q d d a ∧ Within Q e o a m",
                      terms["BXdDense"])
        self.assertIn("BXdHit Q e o F k n", terms["BXdSome"])
        statement = terms["BXdResult"]
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ↔ BXdSome Q e o G", statement)
        self.assertIn("BOFades Q e o (BSpCut Q e o t (BODiv Q e o (BUCoeff Q e o A B h))) l",
                      statement)
        self.assertIn("SameRow Q i j ∧ BUChain Q e o A B i C", statement)
        self.assertIn("BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q ↔ BXdSome Q e o G",
                      statement)

    def test_result_conjunctions(self):
        from review_spacing_density import bodies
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
    @classmethod
    def setUpClass(cls):
        cls.stats = run_path(str(audit.HERE / "readings.py"))["check"]()

    def test_signed_change(self):
        self.assertEqual(self.stats["periods"], 4 * 4 * 16)
        self.assertEqual(self.stats["bounds"], 256000)
        self.assertEqual(self.stats["dense"], 93632)
        self.assertEqual(self.stats["positive"], 229088)
        self.assertEqual(self.stats["negative"], 10319)

    def test_changing_support(self):
        api = run_path(str(audit.HERE / "readings.py"))
        row = api["general"]["coefficients"](2, -1)
        passes = {t: api["restricted"](row, t) for t in (1, 3, 35)}
        def successful(n):
            return {t for t, values in passes.items() if 6 * abs(values[n]) <= n*n}
        self.assertEqual(successful(272), {3})
        self.assertEqual(successful(273), {35})
        self.assertEqual([s[272:274] for s in passes.values()],
                         [[25274, 25460], [12317, 12440], [12344, 12417]])

    def test_placement(self):
        self.assertEqual(self.stats["equal"], 4)
        self.assertEqual(self.stats["different"], 12)


if __name__ == "__main__":
    unittest.main()
