"""Check signed prefix estimates, unchanged input, dependencies and inherited proof."""
import gzip
import json
import re
import unittest

import check_prefix_descent as audit
from check_prefix_descent import BRANCH, NS, points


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
        self.data[NS+"bpz_result"][3].remove(NS+"bsr_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bsr_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bsr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))

    def test_joint_review_coverage(self):
        from review_prefix_descent import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_joint_and_projection(self):
        for name in ("bpz_result", "bpz_return", "bpz_model"):
            self.assertNotIn(NS + "BPzLoss", self.data[NS + name][4])
        graph = points.lock.closure(self.data, NS + "bpz_joint")
        self.assertIn(NS + "BPzLoss", graph)
        self.assertIn(NS + "BOThin", graph)
        self.assertNotIn(NS + "BUBSD", graph)
        self.assertNotIn(NS + "BUIndependent", graph)
        for n in ("BPzAt", "BPzMark", "BPzFixed", "BPzWeight", "BPzLoss", "bpz_quarter",
                  "bpz_mass", "bpz_run", "bpz_recover", "bpz_joint"):
            self.assertIn(NS + n, points.lock.closure(self.data, audit.ENTRY))

    def test_loss_does_not_assume_a_growth_test(self):
        names = points.lock.closure(self.data, NS + "BPzLoss")
        for n in ("BSpSlice", "BOScan", "BOTotal", "BODiv", "BSpGap", "BSmSize", "BPzWeight"):
            self.assertIn(NS + n, names)
        for n in ("BPzSmall", "BPzBound", "BOThin", "BOFades", "BUIndependent"):
            self.assertNotIn(NS + n, names)

    def test_all_readings_are_bound(self):
        src = (audit.HERE / "BPzFixed.lean").read_text().split("theorem bpz_fixed")[0]
        self.assertEqual(src.count("SameRow Q "), 4)
        src = (audit.HERE / "BPzLayer.lean").read_text().split("def BPzMark")[1].split("theorem")[0]
        self.assertIn("∀ b y, BSlFork", src)
        for pos in ("d", "c"):
            self.assertIn("(BSlSlice Q e o " + pos + " u G) i j", src)
        self.assertIn("BSlSeparate Q e o G d t p c u", src)


if __name__ == "__main__":
    unittest.main()
