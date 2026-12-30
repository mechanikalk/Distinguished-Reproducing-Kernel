"""Check fixed cutoffs, signs, shared witnesses and proof dependencies."""
import gzip
import json
import unittest
from runpy import run_path

import check_cell_loss as audit
from check_cell_loss import BRANCH, NS, points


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
                          if not name.startswith("bsd-cell-loss/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byo_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byo_fixed", "BYoRun", "BYoJoint", "byo_joint",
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
        self.data[audit.ENTRY][3].remove(NS+"byn_core")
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

    def test_signed_statements(self):
        from review_cell_loss import statements
        found = {name: " ".join(source.split()) for _, name, file, source in statements()
                 if file.startswith("bsd-cell-loss/")}
        self.assertEqual({NS + name for name in found}, set(self.kinds))
        def ordered(name, *clauses):
            text = found[name]
            for clause in clauses:
                self.assertEqual(text.count(clause), 1, (name, clause))
                text = text.split(clause)[1]
        ordered("BYoCore", "∀ A B h", "∀ i G k", "BORepeat Q e o (BUCoeff Q e o A B h) i G",
                "BEAfter Q e o G e k", "∀ j H", "BORepeat Q e o (BUCoeff Q e o A B h) j H",
                "BWnSlope Q e o H ∧ BWnFlat Q e o H")
        ordered("BYoScan", "am_mul Q e o p p m", "IntrinsicSum Q m e z",
                "BVCell Q e o p x y t", "IntrinsicSum Q u t s", "IntrinsicSum Q l d r",
                "IntrinsicSum Q t d z", "Within Q e o t m", "Within Q e o d m")
        self.assertEqual(found["BYoScan"].count("CountRead Q e o"), 2)
        self.assertEqual(found["BYoScan"].count("BOTotal Q e o"), 2)
        ordered("BYoTest", "∃ b", "∀ N u v δ", "Within Q e o b N", "BMvRead Q e o A B p i F G N u",
                "BMvRead Q e o A B p i (BVInsert Q F x y) G N v", "IntrinsicSum Q v δ u",
                "BEBox Q e o t e N δ ∧ BEBox Q e o d e N δ")
        ordered("byo_response", "BOTotal Q e o G n u", "∃ N δ", "IntrinsicSum Q r e p",
                "am_mul Q e o p n a", "IntrinsicSum Q a r N", "BKAt Q e o G N p δ",
                "am_mul Q e o p u δ", "∀ F x y t d", "BYoScan Q e o A B p F x y t d",
                "∃ v z", "IntrinsicSum Q z δ v")
        ordered("BYoFailure", "∃ N δ", "Within Q e o n N", "am_mul Q e o p u δ",
                "∀ F x y t d", "BYoScan Q e o A B p F x y t d", "∃ v z",
                "IntrinsicSum Q z δ v", "¬ (BEBox Q e o t e N δ ∧ BEBox Q e o d e N δ)")
        ordered("BYoRun", "BPySteps Q e o A B h p i C F G", "BPyStep Q e o A B p F G x y",
                "BUFree Q e o A B C x →", "BPySteps Q e o A B h p j (BUSpan Q e o A B C x)",
                "(BVInsert Q F x y) (BODiv Q e o G)", "∃ t d", "BYoScan Q e o A B p F x y t d")
        ordered("byo_fixed", "BORepeat Q e o (BUCoeff Q e o A B h) i G", "IntrinsicSum Q i e j",
                "BOFades Q e o (BUCoeff Q e o A B h) j ↔", "fun p => BYoRun Q e o A B h i j C F G x y p",
                "∀ t d", "BYoScan Q e o A B p F x y t d", "BYoTest Q e o A B p j F (BODiv Q e o G) x y t d")
        ordered("BYoJoint", "∀ i C F", "BVPick Q e o A B i C F", "∃ G", "∀ j x y",
                "BUPoint Q e o A B x y", "BVFresh Q F x", "BOFades Q e o (BUCoeff Q e o A B h) j ↔",
                "BYoTest Q e o A B p j F (BODiv Q e o G) x y t d", "∀ b", "∃ n u",
                "BOTotal Q e o (BODiv Q e o G) n u", "BYoRun Q e o A B h i j C F G x y p",
                "BYoFailure Q e o A B j (BODiv Q e o G) n u p")

    def test_same_row_clauses(self):
        from review_cell_loss import same_row_mentions, target_references, measurements
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        self.assertIn("BYoJoint", {r[1] for r in refs["BYoFailure"]})
        self.assertIn("BYnJoint", {r[1] for r in refs["BYnMarked"]})
        self.assertNotIn("BOFades", measurements(self.data, NS+"BYnMarked"))
        self.assertNotIn("BUIndependent", measurements(self.data, NS+"BYnJoint"))

    def test_common_equation_and_strict_extension(self):
        from review_cell_loss import measurements
        def scope(name):
            return measurements(self.data, NS + name)
        self.assertEqual(scope("BUIndependent") & (scope("BUCoeff") | scope("BOFades")), {"BUError"})
        self.assertIn("BUError", scope("BYoScan"))
        self.assertIn("BUError", scope("BYoTest"))
        self.assertNotIn("BUSpan", scope("BYoTest"))
        self.assertNotIn("BUSpan", scope("BPyStep"))
        self.assertIn("BUSpan", scope("BPySteps"))
        self.assertTrue({"BUFree", "BSgMeet", "BUSpan", "BPySteps"} <= scope("BYoRun"))
        self.assertIn(NS + "bsg_meet", self.data[NS + "byo_run"][3])

    def test_individual_mark_is_not_identified(self):
        from review_cell_loss import bodies
        pair = " ".join(bodies({"BMvPair"})["BMvPair"].split())
        for term in ("BUFree Q e o o B (fun _ => False) x", "¬ BUFree Q e o o B (fun _ => False) a",
                     "SameRow Q b c ∧ ¬ SameRow Q r v", "∀ n, rc_count Q e o n",
                     "∀ u, BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) x y) G n u ↔",
                     "BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) a o) G n u"):
            self.assertIn(term, pair)
        self.assertIn(NS+"bmv_pair_read", points.lock.closure(self.data, audit.ENTRY))
        self.assertIn(NS+"bmv_exchange", self.data[NS+"bmv_pair_read"][3])

    def test_finite_readings(self):
        import contextlib
        import io
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            run_path(str(audit.HERE / "readings.py"))["check"]()
        self.assertEqual(output.getvalue(), (audit.SAVED / "readings.txt").read_text())
        self.assertIn("7 13 97 61 1724 1297 427 9409 free 43 7 18361 2989 False True", output.getvalue())
        self.assertIn("7 13 97 61 1724 1297 427 9409 root 6 44 2562 18788 True False", output.getvalue())


if __name__ == "__main__":
    unittest.main()
