"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_marks as audit
from check_marks import BRANCH, NS, points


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

    def test_same_grid_and_same_coefficient(self):
        term = self.data[NS + "bmk_compare"]
        statement = " ".join(term[2].replace(NS, "").split())
        self.assertEqual(statement.count("CountRead Q e o (BVLeft Q e o A o p"), 3)
        self.assertEqual(statement.count("BVCell Q e o p"), 2)
        self.assertIn("CountDvd Q e o p h", statement)
        self.assertNotIn(NS + "BVOutside", term[4])
        self.assertNotIn(NS + "BVOutside", self.data[audit.RESULT][3])
        for pair in ("m c u", "m a r", "m b z", "Q r i u", "Q z j u", "Q a b", "Q r z"):
            self.assertIn(pair, statement)
        # The last conjunct is abbreviated in the pretty print. Check its
        # kernel dependencies, its direct supplier and the recorded source.
        self.assertIn(NS + "bmk_count", term[3])
        self.assertIn(NS + "BODiv", term[4])
        self.assertIn(NS + "BUCoeff", term[4])
        count_type = " ".join(self.data[NS + "bmk_count"][2].replace(NS, "").split())
        self.assertIn("BODiv Q e o (BUCoeff Q e o A o h) p v", count_type)
        self.assertIn("IntrinsicSum Q a v p", count_type)
        source = audit.HERE / "BMkCompare.lean"
        ledger = json.loads((audit.SAVED / "summary.json").read_text())
        self.assertEqual(ledger["sources"][str(source.relative_to(audit.ROOT))],
                         audit.sha(source.read_bytes()))
        full = source.read_text().split("theorem bmk_compare", 1)[1].split(":= by", 1)[0]
        signature = " ".join(full.split())
        self.assertEqual(signature.count("BODiv Q e o (BUCoeff Q e o A o h) p d"), 1)
        self.assertTrue(signature.endswith("IntrinsicSum Q a d p ∧ IntrinsicSum Q b d p"))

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
        self.data[NS+"bmk_result"][3].remove(NS+"bpo_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bpo_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bpo_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
