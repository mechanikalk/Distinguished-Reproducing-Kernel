"""Check shared witnesses and the distinct first and second sum tests."""
import gzip
import json
import unittest
from runpy import run_path

import check_strict_return as audit
from check_strict_return import BRANCH, NS, points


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
                          if not name.startswith("bsd-strict-return/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byk_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byk_depth", "byk_trial", "byk_start", "byk_joint",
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
        from review_strict_return import check_order, statements
        found = set()
        for kind, name, location, statement in statements():
            if not location.startswith("bsd-strict-return/"):
                continue
            self.assertEqual(self.kinds[NS+name], "definition" if kind == "def" else kind)
            check_order(name, statement)
            found.add(NS+name)
        self.assertEqual(found, set(self.kinds))

    def test_premise_order(self):
        from review_strict_return import check_order, statements
        sources = {name: text for _, name, loc, text in statements()
                   if loc.startswith("bsd-strict-return/")}
        for name, old, new in [
                ("BYkSplit", "BYjRest Q e o e F", "BYjRest Q e o o F"),
                ("BYkSplit", "BDsPass Q e o R F", "BDsPass Q e o G F"),
                ("BYkPrefix", "∀ h R W", "∃ h R W"),
                ("BYkPrefix", "BCrSmall Q e o W", "BCrSmall Q e o R"),
                ("BYkTrial", "∀ z v", "∃ z v"),
                ("BYkTrial", "¬ BUSpan", "BUSpan"),
                ("BYkTrial", "BYjMark Q e o t z v", "BYjMark Q e o t x v"),
                ("BYkTrial", "test W", "test R"),
                ("BYkDepth", "SameRow Q j l ∧ BOFades", "SameRow Q j l ∨ BOFades"),
                ("BYkDepth", "∀ l R", "∃ l R"),
                ("BYkJoint", "BYjObserved Q e o A B h t", "BYjObserved Q e o A B h h"),
                ("BYkJoint", "BYkPrefix Q e o l G z v", "BYkPrefix Q e o l G x v"),
                ("BYkJoint", "BYkDepth Q e o A B h j G", "BYkDepth Q e o A B h l G"),
                ("BYkJoint", "∀ R, BOData", "∃ R, BOData"),
                ("BYkResult", "∀ i G", "∃ i G"),
                ("BYkStart", "BUFree", "¬ BUFree"),
                ("byk_depth", "IntrinsicSum Q e e n", "IntrinsicSum Q e o n"),
                ("byk_force", "V (BDsPass Q e o R F)", "W (BDsPass Q e o R F)"),
                ("byk_mark", "¬ Whole", "Whole"),
                ("byk_prefix", "¬ BUSpan", "BUSpan"),
                ("byk_trial", "BOAgree Q e o (BODiv Q e o G) R", "BOAgree Q e o G R"),
                ("byk_joint", "i C F", "i C H")]:
            with self.subTest(test=name, mutation=old):
                self.assertIn(old, sources[name])
                with self.assertRaisesRegex(ValueError, "Changed"):
                    check_order(name, sources[name].replace(old, new))

    def test_observations(self):
        from review_strict_return import measurements
        core = measurements(self.data, audit.CORE_ENTRY)
        needed = {"BYkPrefix", "BYkSplit", "BYjRest", "BUCoeff", "BORepeat", "BUFree", "BCrSmall"}
        self.assertTrue(needed <= core, needed - core)
        self.assertFalse(core.intersection({"BUIndependent", "BVPick", "BOFades", "BOThin"}))
        layer = measurements(self.data, NS+"byk_depth")
        self.assertTrue({"BYkDepth", "BUCoeff", "BOFades", "BOThin", "BORepeat"} <= layer)
        self.assertFalse(layer.intersection({"BUFree", "BVPick", "BUIndependent"}))

    def test_joint_step(self):
        from review_strict_return import measurements
        needed = {"BUFree", "BVPick", "BYjObserved", "BYjMark", "BYkPrefix", "BYkTrial", "BYkDepth",
                  "BCrSmall", "BOThin", "BOAgree", "BOFades"}
        for name in ("byk_joint", "byk_start"):
            scope = measurements(self.data, NS+name)
            self.assertTrue(needed <= scope, needed - scope)
            self.assertNotIn("BUIndependent", scope)
        for part in ("byk_depth", "byk_prefix", "byk_trial", "byj_picked"):
            self.assertIn(NS+part, self.data[NS+"byk_joint"][3])

    def test_target_references(self):
        from review_strict_return import target_references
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

    def test_advance_in_expanded_statements(self):
        from review_strict_return import measurements, target_references
        uses = dict(target_references(self.data))["BUAdvance"]
        linked = {n for kind, n, _, _ in uses if kind == "theorem" and
                  measurements(self.data, NS+n) & {"BOThin", "BOFades"}}
        self.assertEqual(linked, {"bcn_marks", "bcn_sample", "bop_slice", "bsp_span"})

    def test_restrictive_clauses(self):
        from review_strict_return import joint_clauses, same_row_mentions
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
        from review_strict_return import same_row_mentions
        report = (audit.SAVED / "review.txt").read_text()
        for label, occurrences in same_row_mentions().items():
            self.assertIn(" ".join([label, str(len(occurrences)), *sorted(occurrences)]), report)
        for name in self.kinds:
            self.assertIn(name[len(NS):], report)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.script = run_path(str(audit.HERE / "readings.py"))
        cls.rows = tuple(cls.script["reader"]["layers"](*cls.script["CURVE"]))

    def test_same_mark_all_depths(self):
        point = self.script["POINT"]
        split = self.script["split"]
        self.assertEqual(self.script["cell"](point, 11), 35)
        for i, (g, h) in enumerate(zip(self.rows, self.rows[1:])):
            for j, trial in enumerate(self.rows):
                self.assertEqual(trial[2], j)
                self.assertEqual(split(g, trial, point, 2)[2], h[2])
                for p in self.script["PRIMES"]:
                    if p > 500:
                        break
                    t = self.script["cell"](point, p)
                    self.assertEqual(split(g, trial, point, 2*p)[2]-h[2*p], t*(j-i-1))
        self.assertEqual([split(self.rows[0], row, point, 22)[2] for row in self.rows],
                         [-34, 1, 36, 71, 106])

    def test_multiple_blanks(self):
        point = self.script["double"](*self.script["POINT"])
        self.assertEqual(point[0].denominator, 52**2)
        split = self.script["split"]
        for g, h in zip(self.rows, self.rows[1:]):
            for n in range(1, 1001):
                self.assertEqual(split(g, h, point, n)[2], h[n])
            trial = list(h)
            for d in (2, 13, 26, 52):
                trial[d] -= d
                for p in (2, 5, 7, 11, 13, 17, 19):
                    self.assertEqual(split(g, trial, point, d*p)[2]-h[d*p],
                                     -d*self.script["cell"](point, p))

    def test_quadratic_width(self):
        point = self.script["POINT"]
        k = 2*point[1].denominator
        for p in self.script["PRIMES"]:
            if p <= 2*abs(point[1].numerator):
                continue
            t = self.script["cell"](point, p)
            self.assertLessEqual(p*p, k*t)
            for d in (1, 2, 4, 8):
                self.assertGreater((2*k*d*d+1)*t, 2*(d*p)**2)


if __name__ == "__main__":
    unittest.main()
