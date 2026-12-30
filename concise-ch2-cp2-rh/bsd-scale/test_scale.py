"""Check the coordinate changes, dependency boundaries and original BSD question."""
import gzip
import json
import unittest

import check_scale as audit
from check_scale import BRANCH, NS, points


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
                          if not name.startswith("bsd-scale/")}, audit.summary()["sources"])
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
        for n in ("bxz_forced", "bxz_chain", "bxz_compare", "bxz_grid", "bxz_prefix", "bxz_late",
                  "BUIndependent", "BOFades", "BUBSD", "BUClaim"):
            self.assertIn(NS+n, deps)
        for n in ("bxz_example", "bxy_mass", "bxy_joint", "BXyCore"):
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
        self.data[audit.ENTRY][3].remove(NS+"bkr_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bkr_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bkr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_scale import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BXz", "bxz_"))},
                             prior - {"bxy_direct", "bxy_return", "bxy_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BXz", "bxz_"))}
            self.assertEqual(additions, set())

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-scale/", report)

    def test_common_definitions(self):
        from review_scale import common
        left, right, _ = common(self.data)
        self.assertEqual({n for n in left & right if n.startswith(NS + "BU")}, {NS + "BUError"})
        self.assertIn(NS + "BUFree", left - right)
        self.assertIn(NS + "BUCount", right - left)
        # A spurious reference from the count into the chain changes the overlap.
        self.data[NS+"BUCount"][3].append(NS+"BUChain")
        with self.assertRaisesRegex(ValueError, "Changed common definitions"):
            common(self.data)

    def test_quantifier_order(self):
        from review_scale import bodies
        defs = {k: " ".join(v.split()) for k, v in bodies(
            {"BXzPrefix", "BXzAgreement", "BXzCore", "BXzExample", "BXzTest", "BXzScale"}).items()}
        self.assertIn("∀ p n, IntrinsicSum Q e e p → rc_count Q e o n → ∃ r a b c d E J g", defs["BXzCore"])
        self.assertIn("BXzAgreement Q e o A B h E J g r ∧ BXzPrefix Q e o E J g n p", defs["BXzCore"])
        self.assertIn("∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m n", defs["BXzPrefix"])
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →", defs["BXzPrefix"])
        self.assertIn("Smaller Q e o z y ∧ ¬ Box Q e o y z", defs["BXzPrefix"])
        self.assertIn("BXzAgreement Q e o o B h E J g r ∧ BUIndependent Q e o E J e", defs["BXzExample"])
        for test in ("BXzScale", "BXzTest"):
            for name in ("BOThin", "BOFades", "BUIndependent", "BUClaim", "BUBSD", "BOTotal"):
                self.assertNotIn(name, defs[test])
        self.assertIn("BUIndependent Q e o A B i ↔ BUIndependent Q e o E J i", defs["BXzAgreement"])
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o (BUCoeff Q e o E J g) i",
                      defs["BXzAgreement"])
        self.assertIn("BUClaim Q e o A B h ↔ BUClaim Q e o E J g", defs["BXzAgreement"])
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B k) i F", defs["BXzAgreement"])
        self.assertIn("∀ n x, BOTotal Q e o F n x ↔ BOTotal Q e o G n x", defs["BXzAgreement"])


class Examples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from runpy import run_path
        cls.load = run_path(str(audit.HERE / "readings.py"))

    def test_all_positions_and_full_products(self):
        for a, b in ((0, 8), (-1, 1), (2, -1), (-1, 0)):
            for r in (1, 2, 5, 7, 11*11, 5*7):
                self.load["verify"](a, b, r)

    def test_delayed_pass(self):
        sample = self.load["sample"]
        self.assertEqual(sample(7), (7, 420, 49, 48, 56, 114, 188))
        self.assertEqual(sample(50)[3:5], (0, 2550))

    def test_fourth_probe(self):
        # x=0,1 and the transverse reading all agree. The cubic coefficient differs.
        self.assertEqual(self.load["probe"](0, 8, 1, 2, 4, 3, 32),
                         [True, True, True, False])


if __name__ == "__main__":
    unittest.main()
