"""Check growth at distinct depths and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_depth_excess as audit
from check_depth_excess import BRANCH, NS, points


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
        self.data[NS+"bmc_result"][3].remove(NS+"bpz_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bpz_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bpz_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_depth_excess import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_same_reading(self):
        from review_depth_excess import bodies
        definitions = bodies({"BMcJoint", "BMcMark", "BMcPeaks", "BMcCancel"})
        joint = definitions["BMcJoint"]
        self.assertIn("BMcPeaks Q e o G k", joint)
        self.assertIn("BMcPeaks Q e o (BSpRough Q e o d G) k", joint)
        self.assertIn("H p x ∧ IntrinsicSum Q c x p", definitions["BMcMark"])
        self.assertIn("am_mul Q e o x x E", definitions["BMcMark"])
        self.assertIn("BClLoss Q e o G m a x c", definitions["BMcPeaks"])
        self.assertIn("BClLoss Q e o G m r s c", definitions["BMcCancel"])

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))


class FiniteReadings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.stats = run_path(str(audit.HERE / "readings.py"))["check"]()

    def test_distinct_depths(self):
        self.assertEqual(self.stats["pairs"], 4 * 10 * 168)
        self.assertEqual(self.stats["zero_earlier"], 803)
        self.assertEqual(self.stats["zero_later"], 113)

    def test_prime_signs_and_loss(self):
        self.assertEqual(self.stats["negative_prime"], 50)
        self.assertEqual(self.stats["negative_square"], 50)
        self.assertEqual(self.stats["large_gap"], 51)
        self.assertEqual(self.stats["earlier_divisors"], 142)
        self.assertEqual(self.stats["loss"], 21454)

    def test_column_gain(self):
        self.assertEqual(self.stats["unit_gain"], 9)
        self.assertEqual(self.stats["larger_gain"], 44)
        self.assertEqual(self.stats["zero_excluded"], 8)
        self.assertEqual(self.stats["zero_failed_gain"], 8)

    def test_cleared_scans(self):
        self.assertEqual(self.stats["slices"], 1615)
        self.assertEqual(self.stats["weighted"], 63)


if __name__ == "__main__":
    unittest.main()
