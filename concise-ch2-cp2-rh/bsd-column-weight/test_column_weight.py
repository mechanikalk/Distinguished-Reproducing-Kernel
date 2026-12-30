"""Check the negative weight comparison, dependency boundaries and original BSD question."""
import gzip
import json
import unittest

import check_column_weight as audit
from check_column_weight import BRANCH, NS, points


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
                          if not name.startswith("bsd-column-weight/")}, audit.summary()["sources"])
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
        for n in ("bxy_choice", "bxy_mass", "bxy_scale", "bxy_harmonic", "bxq_transfer", "bxy_zero"):
            self.assertIn(NS+n, deps)
        for n in ("BUIndependent", "BUFree", "BUBSD", "BLoResult", "BOFades", "BOThin", "BKrTogether", "BHwCut", "BLoChain"):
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
        from review_column_weight import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BXy", "bxy_"))},
                             prior - {"bxq_direct", "bxq_return", "bxq_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BXy", "bxy_"))}
            self.assertEqual(additions, set())

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-column-weight/", report)

    def test_dichotomy_on_the_actual_row(self):
        from review_column_weight import bodies
        defs = bodies({"BXyCore", "BXyLevel", "BXyResult", "BXqSpike"})
        core = " ".join(defs["BXyCore"].split())
        self.assertIn("∀ k N J, rc_count Q e o k → rc_count Q e o N → rc_count Q e o J → "
                      "BXyLevel Q e o (BNpOnly Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) k ∨ "
                      "BXqSpike Q e o (BUCoeff Q e o A B h) N J", core)
        self.assertIn("BEAfter Q e o (BUCoeff Q e o A B h) e N → BAUnbounded", core)
        level = " ".join(defs["BXyLevel"].split())
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n", level)
        self.assertIn("∀ l, rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l", level)
        self.assertIn("∀ u v, am_mul Q e o k l u → BOScan Q e o (BACharge Q e o F l) o n v → Within Q e o u v", level)
        self.assertIn("BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v",
                      " ".join(defs["BXqSpike"].split()))
        self.assertIn("BXqResult Q e o K L ∧ BXyCore Q e o ∧ BXyJoint Q e o", defs["BXyResult"])

    def test_finite_upper_and_scale(self):
        from review_column_weight import bodies
        src = bodies({"bxy_upper", "bxy_scale", "bxy_period"}, theorems=True)
        upper = " ".join(src["bxy_upper"].split())
        self.assertIn("∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ ∀ n l u a y z, rc_count Q e o n → "
                      "¬ SameRow Q n o → BXqBudget Q e o G n k", upper)
        self.assertRegex(" ".join(src["bxy_scale"].split()), r"∃ v, rc_count .*∀ a, rc_count .*BWsHit .* ∨ ∃ y, rc_count .*BMcCover Q e o y v a")
        for sign in ("¬ ", ""):
            self.assertIn("∀ v, F p v → "+sign+"SameRow Q v o", src["bxy_period"])

    def test_same_prime_before_levels(self):
        from review_column_weight import bodies
        defs = bodies({"BXyMarks", "BXyJoint"})
        marks = " ".join(defs["BXyMarks"].split())
        self.assertRegex(marks, r"∀ y, BUSpan .*∀ k, rc_count .*∃ I, BVList .*BPoOrder .*∀ s E G t, rc_count .*∃ g, rc_count .*∀ p, CountPrime")
        self.assertIn("BXwGrid Q e o A B h d k s p y C I ∧ BXqGrid Q e o A B h p ∧ "
                      "BXqLink Q e o (BUCoeff Q e o A B h) E p", marks)
        self.assertIn("BWsTogether Q e o (BUCoeff Q e o A B h) E G g", marks)
        self.assertIn("∀ i, BWsRun Q e o A B h i ↔ BUIndependent Q e o A B i", defs["BXyJoint"])
        self.assertNotIn("BOFades", defs["BXyJoint"])

    def test_explicit_base_conditions(self):
        from review_column_weight import zero_mentions, bodies
        names = zero_mentions()
        self.assertEqual(names, {"BUStep", "BRvTest", "BKQuestion", "BMoTest", "BMagResult", "BMvResult"})
        source = {key: " ".join(value.split()) for key, value in bodies(names).items()}
        for name in ("BUStep", "BRvTest", "BKQuestion", "BMoTest"):
            self.assertIn("BOThin Q e o (BUCoeff Q e o A B h) ∧", source[name])
        self.assertIn("BOThin Q e o (BUCoeff Q e o A B h) →", source["BMagResult"])
        self.assertIn("BMvMeet Q e o A B h o t ↔ BOFades Q e o (BUCoeff Q e o A B h) o", source["BMvResult"])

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

class Examples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from runpy import run_path
        cls.examples = run_path(str(audit.HERE / "readings.py"))

    def test_distinct_zero_columns(self):
        from fractions import Fraction
        check = self.examples["zero_period"]
        self.assertEqual(check(0, 1, [5, 11]), (55, 40, Fraction(16, 55)))
        self.assertEqual(check(0, 1, [5, 5, 11]), (275, 200, Fraction(16, 55)))
        with self.assertRaises(AssertionError):
            check(0, 1, [5, 7])

    def test_first_half_after_omission(self):
        for cut, expected in ((1, 7), (385, 29)):
            series, _, checks = self.examples["scans"](-1, 1, cut)
            self.assertEqual(next(i for i, x in enumerate(series) if 2*x >= 1), expected)
            self.assertGreater(checks, 0)


if __name__ == "__main__":
    unittest.main()
