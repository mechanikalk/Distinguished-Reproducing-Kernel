"""Check signed estimates, their proof boundaries and the fixed rank question."""
import gzip
import json
import unittest
from runpy import run_path

import check_signed_growth as audit
from check_signed_growth import BRANCH, NS, points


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
                          if not name.startswith("bsd-signed-growth/")}, audit.summary()["sources"])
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
        for n in ("byb_sign", "byb_align", "byb_sign_jump", "byb_period", "byb_choose", "byb_mass",
                  "byb_force", "byb_double", "byb_floor", "byb_grow", "byb_alternative", "byb_bound",
                  "BXqSpike", "BUCoeff", "BYbSmall", "BSmSize", "BOTotal", "BEAfter"):
            self.assertIn(NS+n, deps)
        for n in ("byb_joint", "byb_meet", "bya_core", "bya_example", "bxz_core", "bxy_mass",
                  "bxy_joint", "BUIndependent", "BOThin", "BOFades", "BUBSD"):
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
        from review_signed_growth import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BYb", "byb_"))},
                             prior - {"bya_direct", "bya_return", "bya_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BYb", "byb_"))}
            self.assertEqual(additions, set())

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-signed-growth/", report)

    def test_common_definitions(self):
        from review_signed_growth import common
        left, right, _ = common(self.data)
        self.assertEqual({n for n in left & right if n.startswith(NS + "BU")}, {NS + "BUError"})
        self.assertIn(NS + "BUFree", left - right)
        self.assertIn(NS + "BUCount", right - left)
        # A spurious reference from the count into the chain changes the overlap.
        self.data[NS+"BUCount"][3].append(NS+"BUChain")
        with self.assertRaisesRegex(ValueError, "Changed common definitions"):
            common(self.data)

    def test_quantifier_order(self):
        from review_signed_growth import bodies
        defs = bodies({"BYbCore", "BYbJoint", "BYbSmall", "BYbMeet", "BOThin"})
        def ordered(name, *pieces):
            s = " ".join(defs[name].split())
            for part in pieces:
                s = s[s.index(part) + len(part):]
        ordered("BYbCore", "∀ A B h", "BUMask Q e o A B h", "¬ SameRow Q h o", "∀ i G",
                "BORepeat Q e o (BUCoeff Q e o A B h) i G", "∀ m b", "∃ j z", "∀ n x a y",
                "Smaller Q e o a y ∨ BYbSmall Q e o G m b", "∀ m k b",
                "(BYbSmall Q e o (BUCoeff Q e o A B h) m b ∨ BXqSpike Q e o (BUCoeff Q e o A B h) k b)",
                "(BEAfter Q e o (BUCoeff Q e o A B h) e k → BYbSmall Q e o (BUCoeff Q e o A B h) m b)")
        self.assertNotIn("SameRow Q A o", defs["BYbCore"])
        self.assertNotIn("SameRow Q B o", defs["BYbCore"])
        ordered("BYbSmall", "∃ r s v u", "Within Q e o b r", "BOTotal Q e o G r s",
                "BOTotal Q e o (BSmSize Q e o G) r v", "am_mul Q e o m s u", "Box Q e o u v")
        ordered("BOThin", "∀ m", "∃ b", "∀ x u y z", "Within Q e o b x", "BOTotal Q e o G x u",
                "am_mul Q e o m u y", "am_mul Q e o x x z", "Box Q e o y z")
        ordered("BYbJoint", "BUChain Q e o A B i C →", "∃ F G", "BVPick Q e o A B i C F",
                "BORepeat Q e o (BUCoeff Q e o A B h) i G", "∀ t", "∃ s", "∀ p",
                "BPySteps Q e o A B h p i C F G", "BXqGrid Q e o A B h p",
                "BXqLink Q e o (BUCoeff Q e o A B h) i p", "∀ m k b l",
                "BYbMeet Q e o (BUCoeff Q e o A B h) G s m k b l")
        ordered("BYbMeet", "∃ n x a y", "Within Q e o b n", "BOTotal Q e o F n x",
                "BOTotal Q e o (BSmSize Q e o F) n a", "Box Q e o y a", "BOScan Q e o G o n v",
                "BOTotal Q e o (BSmSize Q e o G) n u", "Box Q e o z u", "BACovers Q e o n r",
                "∀ r", "BSpRough Q e o s F", "o n v", "Within Q e o u v", "∨ BXqSpike Q e o F k b")


class Readings(unittest.TestCase):
    def test_exact_prime_identity(self):
        columns = run_path(str(audit.HERE / "readings.py"))["columns"]
        for pair in [(0, 8), (-1, 0), (1, 1), (-5, 6)]:
            blank, count = columns(*pair)
            self.assertTrue(blank)
            self.assertGreater(count, 0)

    def test_repeated_prime(self):
        ratio = run_path(str(audit.HERE / "readings.py"))["ratio"]
        self.assertEqual(ratio([]), (1, 1, 1))
        self.assertEqual(ratio([5, 11]), (55, 40, 72))
        self.assertEqual(ratio([5, 11, 5]), (275, 200, 360))
        with self.assertRaises(ValueError):
            ratio([25])

    def test_distinct_cutoff_tests(self):
        read = run_path(str(audit.HERE / "readings.py"))["read"]
        for a, b, i, m, n, expected in [(0, 8, 0, 30, 505, -8619), (0, 8, 1, 20, 110, -704),
                                         (-1, 1, 0, 20, 330, 5468)]:
            signed, cost, total, square = read(a, b, i, m, n)
            self.assertEqual(signed, expected)
            self.assertLessEqual(cost, total)
            self.assertGreater(cost, square)


if __name__ == "__main__":
    unittest.main()
