"""Test the locked input, all-depth bounds, shared prime and witness order."""
import gzip
import json
import unittest

from test_layer_examples import Examples

import check_layer_mass as audit
from check_layer_mass import BRANCH, NS, points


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
                          if not name.startswith("bsd-layer-mass/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byw_direct"]:
            self.assertIn(audit.qualified(n), deps)
        for n in ("byp_rank", "BYpSpan", "BYpQuiet", "byq_joint", "BYuRank",
                  "BUIndependent", "BUBSD", "BYvFace", "BYsCut", "BYtTogether", "BYtSmall"):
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
        self.data[audit.ENTRY][3].remove(NS+"byv_core")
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

    def test_conjunctions(self):
        from review_layer_mass import same_row_mentions, target_references, REDUCTIONS, reduction_context
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("BYpEmpty", groups[-2] - groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        for _, name, _, text in refs["BUBSD"]:
            with self.subTest(name=name):
                self.assertEqual(text.count("BUBSD"), text.count("BUBSD Q e o ↔"))
        for target in REDUCTIONS:
            seen = {reduction_context(target, text) for _, _, _, text in refs[target]}
            self.assertEqual(seen, {"BUBSD", "BUClaim"}, target)
            self.assertEqual(reduction_context(target, "∀ A B h, " + target + " Q e o A B h"), "inspect")
        self.assertIn("BYuMeet", {entry[1] for entry in refs["BQtFace"]})
        self.assertIn("BYuRank", {entry[1] for entry in refs["BXqSupply"]})
        self.assertIn("byu_meet", {entry[1] for entry in refs["BYuMeet"]})

    def test_generated_match_has_one_owner(self):
        from review_layer_mass import generated_references
        helper = NS+"bsz_down.match_1"
        self.assertEqual(generated_references(self.data, "BInPass"), {helper: NS+"bsz_down"})
        self.data[NS+"byv_three"][3].append(helper)
        with self.assertRaisesRegex(ValueError, "Changed BInPass match helper or owner"):
            generated_references(self.data, "BInPass")

    def test_same_prime_and_order(self):
        from review_layer_mass import bodies, check_order, restrictions
        clauses = restrictions()
        terms = bodies(set(clauses))
        for name, required in clauses.items():
            check_order(name, terms[name], required)
        for name, original, changed in (
            ("BOThin", "∀ x u y z,", "∃ x u y z,"),
            ("BOFades", "BOThin Q e o G", "BOThin Q e o F"),
            ("BUReading", "G p v", "G q v"),
            ("BQtFace", "BUFree Q e o A B C a", "BUFree Q e o A B C x"),
            ("BQtFace", "BVPick Q e o A B j", "BVPick Q e o A B i"),
            ("BYvCore", "A B h) j", "A B h) i"),
            ("BYwAll", "∀ t,", "∃ t,"),
            ("BYwCore", "BYwAll Q e o G ↔ BXqSupply", "BYwAll Q e o F ↔ BXqSupply"),
            ("BYwCore", "BSpRed Q e o G p", "BSpRed Q e o H p"),
            ("BYwCore", "h) i → BYqPay", "h) j → BYqPay"),
            ("BYwFace", "∀ t,", "∃ t,"),
            ("BYwFace", "∀ a H,", "∀ a H, Within Q e o a t →"),
            ("BYwFace", "BYwRed Q e o q p H", "BYwRed Q e o q t H"),
            ("BYwJoint", "BSpRough Q e o t H", "BSpRough Q e o i H"),
            ("BYwFace", "BSpRed Q e o H p", "BSpRed Q e o H q"),
            ("BYwFace", "¬ CountDvd Q e o p u", "¬ CountDvd Q e o q u"),
            ("BYwFace", "BSpRough Q e o u H", "BSpRough Q e o t H"),
            ("BYwJoint", "BYwAll Q e o G ↔ BYwAll Q e o H", "BYwAll Q e o G ↔ BYwAll Q e o G"),
            ("BYwJoint", "BUIndependent Q e o A B j ∧ BYwAll", "BUIndependent Q e o A B i ∧ BYwAll"),
            ("BYwCross", "BClLoss Q e o G t a x c", "BClLoss Q e o G n a x c"),
            ("BYvJoint", "BOFades Q e o", "BUIndependent Q e o"),
            ("BYvFace", "BYvGrid Q e o G m p", "BYvGrid Q e o G m r"),
            ("BYvFace", "∀ m E t,", "∃ m, ∀ E t,"),
            ("BYvGrid", "CountDvd Q e o d a", "CountDvd Q e o d n"),
            ("BYvReturnRun", "Within Q e o n N", "Within Q e o c N"),
            ("BYvReturnRun", "∀ c s N,", "∃ c s N,"),
            ("BYvThree", "BInPass Q e o G", "BInPass Q e o F"),
            ("BYvThree", "BEBox Q e o m e t y", "BEBox Q e o m e s y"),
        ):
            with self.subTest(name=name, change=changed):
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, terms[name].replace(original, changed), clauses[name])

    def test_restrictive_conclusions(self):
        from review_layer_mass import bodies, joint_conclusions
        results = joint_conclusions()
        for name, statement in bodies(set(results), theorems=True).items():
            with self.subTest(name=name):
                self.assertTrue(" ".join(statement.split()).endswith(results[name]))
        # The extraction follows the pick inside the face. Check actual
        # proof dependencies separately from the statement and its name.
        for proof, supplier in (("byw_extract", "byu_extract"), ("byw_face", "bqt_pair"),
                                ("byw_joint", "byw_face"), ("byw_joint", "byw_extract"),
                                ("byv_extract", "byu_extract"), ("byu_extract", "bv_forget"),
                                ("byu_extract", "bt_pick"), ("byv_joint", "byv_face"),
                                ("byv_joint", "byv_extract")):
            self.assertIn(NS+supplier, self.data[NS+proof][3])
        self.assertNotIn(NS+"byv_grid", points.lock.closure(self.data, NS+"byv_extract"))

    def test_successor_hypothesis_visible(self):
        from review_layer_mass import measurements, joint_inputs, joint_scope, mass_scope
        scopes = {name[len(NS):]: measurements(self.data, name) for name in self.data if name.startswith(NS)}
        args = {name: binders for name, _, binders in joint_inputs(self.data, self.args, scopes)}
        expected = {n[len(NS):] for n, row in self.data.items() if n.startswith(NS) and row[1] == "theorem"
                    and (joint_scope(scopes[n[len(NS):]]) or mass_scope(scopes[n[len(NS):]]))}
        self.assertEqual(set(args), expected)
        self.assertTrue({"bu_general", "bpf_chain", "byp_empty", "byw_model", "byw_extract", "byw_face"} <= set(args))
        self.assertIn("BOFades", args["byv_face"]["fade"])
        self.assertIn("BUIndependent", args["byv_face"]["ind"])
        # Both extractions are visible in the wider loss review. Neither
        # extraction uses fading to recover its selection from a cell.
        for n in ("byv_extract", "byw_extract"):
            self.assertTrue(mass_scope(scopes[n]))
            self.assertFalse(joint_scope(scopes[n]))
        self.assertEqual(set(args["byv_extract"]["meet"]), {"BQtFace", "BUFree", "BYqBoth", "BYvFace"})
        self.assertNotIn("byw_direct", args)
        self.assertIn("BUIndependent", args["byw_face"]["ind"])
        self.assertIn("BYwAll", args["byw_face"]["loss"])
        self.assertIn("BUFree", args["byw_extract"]["joint"])
        self.assertNotIn("BOFades", args["byw_extract"]["joint"])

    def test_actual_premises(self):
        from review_layer_mass import measurements
        direct = measurements(self.data, audit.CORE_ENTRY)
        self.assertTrue({"BYwCore", "BOFades", "BOThin", "BUCoeff", "BORepeat", "BYqTail",
                         "BYqBoth", "BYwCross", "BYwAll", "BYqPay", "BOTotal"} <= direct)
        self.assertFalse({"BUIndependent", "BUFree", "BUBSD", "BYvFace"} & direct)
        face = measurements(self.data, NS+"BYwFace")
        self.assertTrue({"BQtFace", "BUFree", "BVPick", "BPyStep", "BXqGrid", "BSpRed", "BYqBoth", "BYwRed"} <= face)
        self.assertFalse({"BOFades", "BOThin", "BUIndependent", "BUBSD"} & face)
        joint = measurements(self.data, NS+"BYwJoint")
        self.assertTrue({"BOFades", "BUIndependent", "BYwFace", "BYwAll"} <= joint)
        self.assertNotIn("BUBSD", joint)
        for name in self.kinds:
            if self.kinds[name] == "theorem":
                for arg, _, _, terms in self.args[name]:
                    with self.subTest(name=name, arg=arg):
                        self.assertFalse({NS+n for n in ("BUBSD", "BUClaim", "BUStep")} & set(terms))


if __name__ == "__main__":
    unittest.main()
