"""Check the prime signs, dependency boundaries and original BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_sign_return as audit
from check_sign_return import BRANCH, NS, points


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.summary = json.loads((audit.SAVED / "summary.json").read_text())
        cls.paths = points.files(pkg=BRANCH)
        cls.kinds = points.declarations(cls.paths, BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_evidence(self):
        # Full recursive inventory runs in replay_checked.py and --inventory.
        self.assertEqual(audit.sha(self.raw), self.summary["kernel_sha256"])
        self.assertEqual(points.fingerprints(self.paths), self.summary["sources"])
        self.assertEqual(self.summary[audit.LEDGER_KEY], audit.BSD_LEDGER)
        self.assertEqual({p for p in self.paths if p.parent == audit.HERE},
                         set(audit.HERE.glob("*.lean")))
        self.assertEqual({name: digest for name, digest in self.summary["sources"].items()
                          if not name.startswith("bsd-sign-return/")}, audit.summary()["sources"])
        self.assertEqual({NS+info[0] for info in self.kernel[2]}, self.kinds.keys())
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        points.check_routes(self.data, scopes, BRANCH)
        points.lock.validate(self.data, self.args, [audit.ENTRY])
        self.assertEqual(self.kinds.keys() - scopes[audit.ENTRY], {audit.MODEL})
        self.assertEqual(len(self.args), self.summary["recorded_theorems"])
        self.assertEqual(len(scopes[audit.ENTRY] & self.args.keys()), self.summary["general_theorems"])
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_direct_input_and_dependencies(self):
        points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])
        deps = points.lock.closure(self.data, audit.CORE_ENTRY)
        aggregate = points.lock.closure(self.data, audit.ENTRY)
        self.assertLess(deps, aggregate)
        self.assertIn(points.lock.ANCHOR, deps)
        anchor = points.lock.closure(self.data, points.lock.ANCHOR)
        report = (audit.SAVED / "review.txt").read_text()
        added = report.split("including the direct theorem\n", 1)[1].splitlines()
        self.assertEqual(added, [self.data[n][1]+" "+n for n in sorted(deps-anchor)])
        for n in ("blj_pair", "BLjGrow", "BLjClear", "BSpRed", "BSpSame", "BLjPair", "blj_prime"):
            self.assertIn(NS+n, deps)
        for n in ("BUBSD", "BLoResult", "BUIndependent", "BUFree", "BOFades", "BOThin", "BLoChain"):
            self.assertIn(NS+n, aggregate)
            self.assertNotIn(NS+n, deps)
        self.args[audit.CORE_ENTRY].append(["premise", True, "Exists", ["Exists"]])
        with self.assertRaisesRegex(ValueError, "Changed input"):
            points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])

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
        self.data[audit.ENTRY][3].remove(NS+"blo_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"blo_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"blo_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_sign_return import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        earlier = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), earlier.keys())
        for pair, prior in earlier.items():
            self.assertEqual(now[pair] - {"blj_chain", "BLjCore"}, prior)
        self.assertIn("blj_chain", now[("BUIndependent", "BOFades")])
        self.assertIn("bzk_rank", earlier[("BUIndependent", "BOFades")])

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-sign-return/", report)

    def test_power_pair_fixed_before_layer(self):
        from review_sign_return import bodies
        text = " ".join(bodies({"BLjPair"})["BLjPair"].split())
        lead, layers = text.split("∀ i G,")
        for term in ("rpow_at Q e o p j d", "am_mul Q e o p d b", "rpow_at Q e o p l b",
                     "BLjClear Q e o F p k", "F d x", "BInJump Q e o F d x"):
            self.assertIn(term, lead)
        for term in ("BORepeat Q e o F i G", "Within Q e o i E", "BLjClear Q e o G p k",
                     "BInJump Q e o G d y", "BInJump Q e o G b y",
                     "BLjClear Q e o G p j → ∀ t H", "Within Q e o i t → BLjClear Q e o H p j"):
            self.assertIn(term, layers)

    def test_scope_of_extra_signs(self):
        from review_sign_return import bodies
        direct = " ".join(bodies({"BLjPrimes"})["BLjPrimes"].split())
        self.assertIn("E p ↔ BSpRed Q e o (BUCoeff Q e o A B h) p", direct)
        self.assertIn("BSpRed Q e o G p ↔ BLjPair", direct)
        self.assertNotIn("BOFades", direct)
        core = " ".join(bodies({"BLjCore"})["BLjCore"].split())
        pre, post = core.split("∀ s, BOFades Q e o (BUCoeff Q e o A B h) s →")
        self.assertIn("BClOften", pre)
        self.assertNotIn("BUIndependent", pre)
        self.assertIn("∀ k, BUIndependent Q e o A B k ↔ ∃ C", post)
        self.assertIn("BLoChain Q e o A B h p k C ∧ BLjPair", post)

    def test_result_conjunctions(self):
        from review_sign_return import bodies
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
        cls.samples = run_path(str(audit.HERE / "readings.py"))

    def test_fixed_first_power_would_be_too_strong(self):
        ids, cols = self.samples["example"](307)
        self.assertEqual(ids, [1, 2, 2, 2])
        self.assertEqual([col[0] for col in cols], [-1, 0, 1, 2])
        self.assertEqual([col[1] for col in cols], [-306, -306, -305, -303])

    def test_exception_cannot_be_dropped(self):
        ids, cols = self.samples["example"](5)
        self.assertEqual(ids, [1, 1, 1, 4])
        self.assertEqual(cols[-1], [0, 1, 7, -11])

    def test_omission_kept(self):
        with self.assertRaisesRegex(ValueError, "omitted"):
            self.samples["columns"](-4, 1, 229, 3, 10)

    def test_weight_examples(self):
        seen, steps = self.samples["transfers"]()
        self.assertGreater(seen, 0)
        self.assertEqual(steps, 35)

    def test_totals(self):
        checked, shifted, jumps = self.samples["check"]()
        self.assertGreater(checked, shifted)
        self.assertGreater(shifted, 0)
        self.assertGreater(jumps, 0)


if __name__ == "__main__":
    unittest.main()
