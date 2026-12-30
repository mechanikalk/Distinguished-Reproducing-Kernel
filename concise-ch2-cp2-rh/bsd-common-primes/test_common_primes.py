"""Check fixed cutoffs, signs, shared witnesses and proof dependencies."""
import gzip
import json
import unittest
from runpy import run_path

import check_common_primes as audit
from check_common_primes import BRANCH, NS, points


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
                          if not name.startswith("bsd-common-primes/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["bym_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("bym_marks", "BYmMarks", "BYmJoint", "bym_joint",
                  "BUIndependent", "BUBSD", "BOFades", "BVPick"):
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
                    idx = deps.index(audit.qualified(dependency))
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

    def test_direct_shapes(self):
        from review_common_primes import check_order, statements
        found = set()
        for kind, name, location, statement in statements():
            if not location.startswith("bsd-common-primes/"):
                continue
            self.assertEqual(self.kinds[NS+name], "definition" if kind == "def" else kind)
            check_order(name, statement)
            found.add(NS+name)
        self.assertEqual(found, set(self.kinds))

    def test_premise_order(self):
        from review_common_primes import EXPECTED, check_order
        changes = (
            ("BYmGain", "Smaller Q e o d n", "Within Q e o d n"),
            ("BYmGain", "BYmMass Q e o G n r n v", "BYmMass Q e o G n r r v"),
            ("BYmGain", "BEBox Q e o j k n v", "BEBox Q e o m k n v"),
            ("BYmBase", "p r) F) n", "p r) G) n"),
            ("BYmBase", "BLAt Q e o G", "BLAt Q e o F"),
            ("BYmRead", "p r) G", "p r) F"),
            ("BYmError", "Box Q e o t l", "Box Q e o l t"),
            ("BYmFit", "∃ v t", "∀ v t"),
            ("BYmEvery", "∀ v t", "∃ v t"),
            ("BYmPass", "∀ n,", "∃ n,"),
            ("BYmPass", "BYmRead Q e o F G", "BYmRead Q e o G F"),
            ("BYmMarks", "∃ t d C H b", "∃ t d b"),
            ("BYmMarks", "∀ n r,", "∀ n r, ∃ C H,"),
            ("BYmMarks", "G t d", "G d t"),
            ("BYmMarks", "Within Q e o t r", "Within Q e o r t"),
            ("BYmMarks", "IntrinsicSum Q v y p", "IntrinsicSum Q v d p"),
            ("BYmJoint", "BUCoeff Q e o A B h", "BUCoeff Q e o B A h"),
            ("bym_limit", "BYmFit Q e o G i j b", "BYmFit Q e o G i m b"),
            ("bym_restore", "am_mul Q e o i u t", "am_mul Q e o e u t"),
        )
        for name, old, new in changes:
            with self.subTest(name=name, old=old):
                self.assertIn(old, EXPECTED[name])
                with self.assertRaisesRegex(ValueError, "Changed order or comparison"):
                    check_order(name, EXPECTED[name].replace(old, new))

    def test_single_precision(self):
        from review_common_primes import measurements
        scope = measurements(self.data, NS+"bym_limit")
        self.assertTrue({"BYmFit", "BYmMass", "BYmError", "BYlCut", "BOTotal"} <= scope)
        self.assertFalse({"BUIndependent", "BUCoeff", "BOFades", "BOThin"} & scope)

    def test_joint_step(self):
        from review_common_primes import measurements
        scope = measurements(self.data, NS+"bym_joint")
        self.assertTrue({"BUCoeff", "BORepeat", "BUIndependent", "BOFades",
                         "BYmPass", "BYmRead", "BYmMarks", "BYlCut", "BVLeft"} <= scope)
        self.assertFalse({"BUBSD", "BUClaim", "BUStep"} & scope)

    def test_target_references(self):
        from review_common_primes import target_references
        refs = dict(target_references(self.data))
        report = (audit.SAVED / "review.txt").read_text()
        for target, count in (("BUBSD", 25), ("BUClaim", 23), ("BUStep", 4), ("BUAdvance", 20)):
            self.assertEqual(len(refs[target]), count)
            self.assertIn(f"{target} direct references in statements and definitions {count}", report)
        for _, name, _, statement in refs["BUBSD"]:
            with self.subTest(name=name):
                self.assertEqual(statement.count("BUBSD"), 1)
                self.assertIn("BUBSD Q e o ↔", statement)
        self.assertEqual({name for _, name, _, text in refs["BUClaim"]
                          if "BUClaim Q e o A B h ↔" not in text},
                         {"BUBSD", "BDsLayer", "BXzCore", "bxz_restrict"})
        self.assertEqual({name for _, name, _, _ in refs["BUStep"]},
                         {"bu_step", "BUGeneral", "bu_universal", "BUResult"})

    def test_zero_suppliers(self):
        from review_common_primes import same_row_mentions, target_references
        hits = same_row_mentions()["Depth zero on the original coefficient"]
        self.assertEqual(hits, {"BKQuestion", "BMagResult", "BMoTest", "BMvResult", "BRvTest", "BUStep"})
        refs = dict(target_references(self.data))
        for test, helpers in (("BKQuestion", {"bk_question", "BKJoint", "bk_universal", "BKResult"}),
                              ("BMoTest", {"bmo_test", "bmo_bridge", "BMoResult"}),
                              ("BRvTest", {"brv_test", "brv_bridge", "BRvResult"})):
            self.assertEqual({name for _, name, _, _ in refs[test]}, helpers)
            for _, name, _, text in refs[test]:
                with self.subTest(name=name):
                    where = text.index(test + " Q e o")
                    self.assertRegex(text[:where], r"(BUClaim Q e o A B h ↔|BUBSD Q e o ↔ ∀ A B)")
        self.assertEqual({n for _, n, _, _ in refs["BMvMeet"]}, {"bmv_meet", "BMvResult"})
        self.assertEqual({n for _, n, _, _ in refs["BYlSmall"]}, {"BYlJoint"})
        self.assertEqual({n for _, n, _, _ in refs["BYlMarks"]}, {"byl_collect", "byl_marks", "BYlJoint"})

    def test_advance_in_expanded_statements(self):
        from review_common_primes import measurements, target_references
        uses = dict(target_references(self.data))["BUAdvance"]
        linked = {n for kind, n, _, _ in uses if kind == "theorem" and
                  measurements(self.data, NS+n) & {"BOThin", "BOFades"}}
        self.assertEqual(linked, {"bcn_marks", "bcn_sample", "bop_slice", "bsp_span"})

    def test_restrictive_clauses(self):
        from review_common_primes import joint_clauses, same_row_mentions
        clauses = {name: " ".join(text.split()) for name, _, text in
                   joint_clauses(self.data, same_row_mentions())}
        comparison = clauses["BCrResult"]
        self.assertIn("(BUBSD Q e o ↔ ∀ A B", comparison)
        self.assertIn("(BUIndependent Q e o A B i ↔ BCrFixed Q e o t G)) ∧ ∀ A B", comparison)
        self.assertIn("(BOFades Q e o (BUCoeff Q e o A B h) i ↔ BCrFixed Q e o t G)", comparison)
        self.assertIn("BCrSmall Q e o (BSmSize Q e o G)", clauses["BMagResult"])
        self.assertIn("¬ BOThin Q e o (BSmSize Q e o (BUCoeff Q e o A B h))", clauses["BMagResult"])
        self.assertIn("BUIndependent Q e o A B i ∧ BOFades Q e o (BUCoeff Q e o A B h) i",
                      clauses["bmv_meet"])
        self.assertIn("BOThin Q e o (BODiv Q e o G) ↔ BUAdvance Q e o A B s", clauses["BUStep"])

    def test_joint_review(self):
        from review_common_primes import same_row_mentions
        report = (audit.SAVED / "review.txt").read_text()
        for label, occurrences in same_row_mentions().items():
            self.assertIn(" ".join([label, str(len(occurrences)), *sorted(occurrences)]), report)
        for name in self.kinds:
            self.assertIn(name[len(NS):], report)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.script = run_path(str(audit.HERE / "readings.py"))

    def test_finite_checks(self):
        changes = self.script["inspect"]()
        self.assertEqual(changes[0], (-986936, -986936, 0))
        self.assertEqual(changes[1], (-1028240, -7266930, 74938))
        self.assertEqual(changes[2], (386163164, 373535908, 149876))
        self.assertEqual(changes[4], (19228063352, 19202209336, 299752))

    def test_two_ranges(self):
        self.assertEqual(self.script["check_gain"](), 10)


if __name__ == "__main__":
    unittest.main()
