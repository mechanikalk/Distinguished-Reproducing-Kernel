"""Check the weight comparisons, dependency boundaries and original BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_column_drift as audit
from check_column_drift import BRANCH, NS, points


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
                          if not name.startswith("bsd-column-drift/")}, audit.summary()["sources"])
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
        for n in ("bcd_growth", "bcd_advance", "bpy_full", "bv_power", "bcd_spacing", "bcd_rule", "bcd_pack"):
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
        self.data[audit.ENTRY][3].remove(NS+"bwy_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bwy_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bwy_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_column_drift import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        earlier = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), earlier.keys())
        for pair, prior in earlier.items():
            self.assertEqual(now[pair], prior)
        self.assertIn("blj_chain", now[("BUIndependent", "BOFades")])
        self.assertIn("bzk_rank", earlier[("BUIndependent", "BOFades")])

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-column-drift/", report)

    def test_shared_layer_and_uniform_exclusion(self):
        from review_column_drift import bodies
        bound = " ".join(bodies({"BCdDrift"})["BCdDrift"].split())
        lead, scans = bound.split("∀ n x y a u v z,")
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G → ∃ g s,", lead)
        self.assertIn("∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t", lead)
        self.assertNotIn("BCdGood", bound)
        for term in ("BSpRough Q e o t G))) n x", "BSpRough Q e o t (BODiv Q e o G)))) n y"):
            self.assertEqual(scans.count(term), 2)
        for term in ("BPgUnit Q e o t", "am_mul Q e o g x u → am_mul Q e o g y v",
                     "∀ k, rc_count Q e o k → ∃ b,", "Within Q e o b n",
                     "am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y"):
            self.assertIn(term, scans)

    def test_support_of_changes(self):
        from review_column_drift import bodies
        result = " ".join(bodies({"BCdCore"})["BCdCore"].split())
        self.assertIn("¬ SameRow Q x y → BSpAvoid Q e o t d", result)
        self.assertIn("¬ SameRow Q p q ∧ CountDvd Q e o p d ∧ CountDvd Q e o q d", result)
        self.assertIn("BCdRest Q e o t G n r → BCdRest Q e o t (BODiv Q e o G) n s", result)
        self.assertIn("IntrinsicSum Q s z p → Within Q e o p r", result)

    def test_result_conjunctions(self):
        from review_column_drift import bodies
        names = {n[len(NS):] for n, row in self.data.items() if n.startswith(NS)
                 and row[1] == "definition" and NS + "BUBSD" in row[3]}
        self.assertEqual(len(names), 13)
        for name, statement in bodies(names).items():
            with self.subTest(declaration=name):
                self.assertEqual(len(re.findall(r"\bBUBSD\b", statement)), 1)
                self.assertIn("BUBSD Q e o ↔ ∀ A B", statement)

    def test_no_fading_in_split(self):
        for name in ("bwy_split", "bwy_run", "bwy_transfer_mass"):
            deps = points.lock.closure(self.data, NS+name)
            for forbidden in ("BUBSD", "BUClaim", "BOFades", "BOThin", "bws_rank"):
                self.assertNotIn(NS+forbidden, deps)

    def test_nested_freedom(self):
        from review_column_drift import measurements
        scope = measurements(self.data, NS+"BWsRun")
        self.assertLessEqual({"BPySteps", "BSgMeet", "BWsTogether", "BAUnbounded",
                              "BUSpan", "BUPoint", "BOTotal"}, scope)
        self.assertTrue(scope.isdisjoint({"BUFree", "BUIndependent", "BOFades", "BOThin"}))
        path = ("bwy_split", "bwy_run", "bws_chain", "bpy_rank", "bpy_chain", "bsg_meet")
        for outer, inner in zip(path, path[1:]):
            self.assertIn(NS+inner, self.data[NS+outer][3])

    def test_curve_claims(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUClaim" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("BUClaim Q e o A B h ↔", " ".join(row[2].replace(NS, "").split()))

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))


class FiniteReadings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = run_path(str(audit.HERE / "readings.py"))

    def test_identities(self):
        self.assertEqual(self.r["sample"](), (490, 18290, 970))

    def test_signed_example(self):
        self.assertEqual(self.r["compare"](-4, 1, 0, 1000),
                         (177, 12, 3, 604952, 524612, -522613, 1999))

    def test_weight(self):
        for n in range(65):
            for d in range(1, n+3):
                self.assertEqual(self.r["weight"](n, d), sum(n+1-i for i in range(d, n+1, d)))

    def test_rejections(self):
        for args in ((0, 0, 1, 100), (-1, 1, -1, 30), (-1, 1, 1, 1001), (-1, 1, 1, 100, 0)):
            with self.assertRaises(ValueError):
                self.r["compare"](*args)


if __name__ == "__main__":
    unittest.main()
