"""Check effect of finite line closure and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_finite_span as audit
from check_finite_span import BRANCH, NS, points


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
        self.data[NS+"bzk_result"][3].remove(NS+"bxd_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bxd_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bxd_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_finite_span import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.supplier.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows} | {"bzk_rank"}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_same_reading(self):
        from review_finite_span import bodies
        terms = bodies({"BZkNow", "BZkTail", "BZkRead", "BZkMark", "BZkResult"})
        self.assertIn("∃ r p, rc_count Q e o r", terms["BZkNow"])
        self.assertIn("(BOTotal Q e o G)", terms["BZkNow"])
        self.assertIn("BARead Q e o A B p (fun _ _ => False) a s", terms["BZkMark"])
        self.assertIn("¬ SameRow Q t s", terms["BZkMark"])
        self.assertIn("BSqAt Q e o A B m q v e p n t", terms["BZkMark"])
        self.assertIn("am_mul Q e o x x n → ∃ r", terms["BZkTail"])
        self.assertIn("BZkRead Q e o r C (BZkMark Q e o A B m q v p n G) z", terms["BZkTail"])
        self.assertIn("IntrinsicSum Q u t v → am_mul Q e o m m v → S t", terms["BZkRead"])
        self.assertEqual(terms["BZkRead"].count("BZkOn Q e o r H m b"), 3)
        self.assertIn("BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j",
                      terms["BZkResult"])

    def test_direction_of_recovery(self):
        from review_finite_span import bodies
        step = bodies({"BZkStep"})["BZkStep"]
        self.assertIn("¬ U C x", step)
        self.assertIn("∀ y, U (fun a => C a ∨ SameRow Q x a) y → ¬ U C y", step)
        self.assertIn("∃ z, U (fun a => C a ∨ SameRow Q y a) z ∧ ¬ U C z", step)
        self.assertIn("¬ U (fun a => C a ∨ SameRow Q z a) y", step)

    def test_result_conjunctions(self):
        from review_finite_span import bodies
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

    def test_false_passes(self):
        self.assertEqual(self.stats["false_singletons"], 44)
        self.assertEqual(self.stats["faces"], 28)

    def test_recovery(self):
        self.assertEqual(self.stats["squares"], 992)
        self.assertEqual(self.stats["queries"], 5952)


if __name__ == "__main__":
    unittest.main()
