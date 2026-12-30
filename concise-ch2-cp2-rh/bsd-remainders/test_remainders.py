"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_remainders as audit
from check_remainders import BRANCH, NS, points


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

    def test_no_auxiliary_support_in_public_comparisons(self):
        # Check the actual kernel expressions for the conclusion and
        # the local theorem types. The proofs may use a common multiple.
        helpers = {NS + key for key in ("BQrOuter", "BACovers", "BFsInside")}
        for key in ("BRmResult", "brm_detect", "brm_short", "brm_marks", "brm_absolute", "brm_square"):
            row = self.data[NS + key]
            expression = row[3 if row[1] == "definition" else 4]
            with self.subTest(key=key):
                self.assertFalse(helpers.intersection(expression))
                self.assertIn(NS + "CountPrime", expression)
                self.assertIn(NS + "Within", expression)

    def test_one_trial_row_and_two_fixed_weights(self):
        # Look at the actual signature as well as its constant dependencies.
        statement = " ".join(self.data[NS+"brm_detect"][2].replace(NS, "").split())
        self.assertEqual(statement.count("BLAt Q e o I "), 2)
        self.assertEqual(statement.count("BLWeight Q e o G"), 1)
        self.assertEqual(statement.count("BLWeight Q e o (BODiv Q e o G)"), 1)
        self.assertIn("BKAt Q e o G n", statement)
        self.assertIn("BOAgree Q e o (BODiv Q e o G) I", statement)
        self.assertIn("BSmSize Q e o (BLAt Q e o (BODiv Q e o G)", statement)
        self.assertNotIn("I e e", statement)

    def test_first_sum_suffices_for_remainders(self):
        for name in ("brm_weight", "brm_absolute", "brm_square"):
            deps = points.lock.closure(self.data, NS + name)
            with self.subTest(name=name):
                self.assertIn(NS + "BCrSmall", deps)
                self.assertNotIn(NS + "BOThin", deps)
                self.assertNotIn(NS + "BOFades", deps)
                self.assertNotIn(NS + "BUFree", deps)

    def test_same_families_in_both_scans(self):
        # The kernel printer abbreviates the tail of brm_marks. Use the
        # complete type dependencies, the replayed source and the unabridged
        # kernel type of bsm_pair, the direct supplier of the two paths.
        term = self.data[NS + "brm_marks"]
        self.assertIn(NS + "bsm_pair", term[3])
        for dep in ("BVPick", "BGdPath", "BUSpan", "BVInsert", "BLAt", "BODiv"):
            self.assertIn(NS + dep, term[4])
        self.assertIn("∀ (r z n : X)", " ".join(term[2].split()))
        source = audit.HERE / "BRmMarks.lean"
        ledger = json.loads((audit.SAVED / "summary.json").read_text())
        self.assertEqual(ledger["sources"][str(source.relative_to(audit.ROOT))],
                         audit.sha(source.read_bytes()))
        full = source.read_text().split("theorem brm_marks", 1)[1].split(":= by", 1)[0]
        supplier = self.data[NS + "bsm_pair"][2].replace(NS, "")
        for text in (full, supplier):
            statement = " ".join(text.split())
            self.assertNotIn("⋯", statement)
            self.assertEqual(statement.count("BVPick Q e o A B"), 2)
            self.assertEqual(statement.count("BGdPath Q e o f K L A B"), 2)
            self.assertEqual(statement.count("BUSpan Q e o A B C a"), 2)
            self.assertEqual(statement.count("BVInsert Q H a c"), 3)
            self.assertEqual(statement.count("BLAt Q e o (BODiv Q e o G)"), 3)
            self.assertIn("BGdPath Q e o f K L A B p m C H", statement)
            self.assertIn("BGdPath Q e o f K L A B p m (BUSpan Q e o A B C a) (BVInsert Q H a c)", statement)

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
        self.data[NS+"brm_result"][3].remove(NS+"bsm_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bsm_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bsm_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
