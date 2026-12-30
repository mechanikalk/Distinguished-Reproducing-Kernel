"""Check the signed differences, dependency boundaries and original BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_proper_return as audit
from check_proper_return import BRANCH, NS, points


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
                          if not name.startswith("bsd-proper-return/")}, audit.summary()["sources"])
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
        for n in ("bvu_sub", "bvu_growth", "bvu_jump", "bvu_excess", "bex_back", "BOFades", "BOThin"):
            self.assertIn(NS+n, deps)
        for n in ("BUBSD", "BLoResult", "BUIndependent", "BUFree", "BKrTogether", "BHwCut", "BLoChain"):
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
        from review_proper_return import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        earlier = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), earlier.keys())
        for pair, prior in earlier.items():
            self.assertEqual(now[pair] - {"BVuJoint", "bvu_single"}, prior)
        self.assertIn("BVuJoint", now[("BUIndependent", "BOFades")])
        self.assertIn("bvu_single", now[("BUIndependent", "BOFades")])
        self.assertIn("blj_chain", now[("BUIndependent", "BOFades")])
        self.assertIn("bzk_rank", earlier[("BUIndependent", "BOFades")])

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-proper-return/", report)

    def test_one_terminal_fade(self):
        from review_proper_return import bodies
        signatures = bodies({"bvu_layers", "bvu_growth", "bvu_jump", "bvu_excess"}, True)
        for n in ("bvu_layers", "bvu_growth"):
            s = " ".join(signatures[n].split())
            self.assertEqual(s.count("BOFades"), 1)
            self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) k", s)
            self.assertIn("BInStack Q e o (BUCoeff Q e o A B h) i G", s)
            self.assertIn("BORepeat Q e o G j H", s)
            self.assertIn("IntrinsicSum Q i j l", s)
            self.assertNotRegex(s, r"BOThin|BUIndependent|BVuBack Q e o H →")
        self.assertIn("Within Q e o l k → BVuRuns Q e o H", signatures["bvu_growth"])
        self.assertIn("Smaller Q e o l k → BVuExcess Q e o i r H", signatures["bvu_growth"])
        self.assertNotIn("BOFades", signatures["bvu_jump"])
        self.assertNotIn("BOFades", signatures["bvu_excess"])

    def test_same_rows_and_endpoint(self):
        from review_proper_return import bodies
        raw = bodies({"BVuCore", "BVuRows", "BVuJump", "BVuRuns", "BVuJoint", "BVuExcess"})
        b = {n: " ".join(value.split()) for n, value in raw.items()}
        self.assertIn("∃ W, BVuRows Q e o q i (BUCoeff Q e o A B h) G W", b["BVuCore"])
        self.assertEqual(b["BVuRows"].count("BOFades"), 1)
        self.assertIn("BInStack Q e o (BAOnes Q e) i W ∧ ∀ j H, BORepeat Q e o G j H", b["BVuRows"])
        self.assertIn("BInLast Q e o H m x", b["BVuRows"])
        self.assertIn("BVuJump Q e o i j r F H p", b["BVuRows"])
        self.assertIn("am_mul Q e o p r m → am_mul Q e o i i d", b["BVuJump"])
        self.assertIn("IntrinsicSum Q i e l → am_mul Q e o j l z", b["BVuJump"])
        self.assertIn("BInJump Q e o H m y ↔ IntrinsicSum Q x z y", b["BVuJump"])
        self.assertIn("Smaller Q e o v o ∧ ∀ W", b["BVuExcess"])
        self.assertIn("BSzKeep Q e o W W) n x", b["BVuExcess"])
        self.assertIn("BSzRest Q e o W H) n y ∧ Smaller Q e o o x ∧ IntrinsicSum Q x y v", b["BVuExcess"])
        self.assertIn("BWnRoot Q e o n r ∧ am_mul Q e o C r l ∧ ∀ j", b["BVuRuns"])
        self.assertIn("BVuRows Q e o q i (BUCoeff Q e o A B h) G W ∧ (∀ a H", b["BVuJoint"])
        self.assertIn("BSzGrid Q e o A B h i r V W G p ∧ ∀ j H", b["BVuJoint"])

    def test_single_direction(self):
        from review_proper_return import bodies
        raw = bodies({"BVuJoint", "BVuTest"})
        joint, test = (" ".join(raw[k].split()) for k in ("BVuJoint", "BVuTest"))
        self.assertIn("BUIndependent Q e o A B e ↔ BVuTest Q e o A B h q a i H G W", joint)
        self.assertIn("∀ C, BUChain Q e o A B i C →", joint)
        self.assertIn("BInGrid Q e o A B h l r t V G p ∧ BPtMarks Q e o A B h V v b p", test)
        self.assertIn("BSzGrid Q e o A B h l t V W U p ∧ ∀ k R, BORepeat Q e o U k R →", test)
        self.assertIn("BVuJump Q e o l k t (BUCoeff Q e o A B h) R p", test)
        self.assertNotRegex(test, r"BUChain|BUFree|BUIndependent|BOFades|BCuCorners|BVPick")

    def test_zero_and_joint_clauses(self):
        from review_proper_return import bodies
        tests = bodies({"BMvMeet", "BMvResult", "BUStep", "BMagResult", "BKQuestion", "BRvTest", "BMoTest"})
        tests = {n: " ".join(value.split()) for n, value in tests.items()}
        for name in ("BUStep", "BKQuestion", "BRvTest", "BMoTest"):
            self.assertIn(": Prop := BOThin Q e o (BUCoeff Q e o A B h) ∧", tests[name])
        self.assertIn("(BOThin Q e o (BUCoeff Q e o A B h) →", tests["BMagResult"])
        self.assertIn("(BMvMeet Q e o A B h o t ↔ BOFades Q e o (BUCoeff Q e o A B h) o)", tests["BMvResult"])
        self.assertIn("BPySteps Q e o A B h p i C F G ∧", tests["BMvMeet"])
        self.assertIn("BMvRead Q e o A B p i F G n x ∧ BEBox Q e o k e n x", tests["BMvMeet"])
        claims = bodies({"bmv_meet", "bwy_split", "bwy_start"}, True)
        self.assertIn("BUIndependent Q e o A B i ∧ BOFades Q e o (BUCoeff Q e o A B h) i",
                      " ".join(claims["bmv_meet"].split()))
        self.assertIn("BUIndependent Q e o A B k ∧ BWsRun Q e o A B h o",
                      " ".join(claims["bwy_split"].split()))
        self.assertIn("(fade : BOFades Q e o (BUCoeff Q e o A B h) i) : BWsRun Q e o A B h o",
                      " ".join(claims["bwy_start"].split()))

    def test_result_conjunctions(self):
        from review_proper_return import bodies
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
        from review_proper_return import measurements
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

    def test_triangle(self):
        count, jumps, negative = self.r["sample"]()
        self.assertEqual((count, jumps, len(negative)), (315, 20580, 19))
        self.assertIn((-4, 1, 1, 1, 2, 449, 21418, -21474, -56), negative)

    def test_depth_offset(self):
        for i, j, row, stopped in self.r["rows"](-4, 1):
            if (i, j) == (2, 3):
                # a_5 = -3 and 5 times the first unit index is 20.
                self.assertEqual(row[20], -3 + 4 + 3*3)
                self.assertEqual(stopped[20], 0)
                self.assertEqual(stopped[4], 1)
                return
        self.fail("Missing mixed row")


if __name__ == "__main__":
    unittest.main()
