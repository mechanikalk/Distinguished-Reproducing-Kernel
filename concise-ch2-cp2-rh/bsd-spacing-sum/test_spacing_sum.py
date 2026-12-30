"""Check the doubling spacings and the common signed endpoint."""
import gzip
import json
import unittest
from runpy import run_path

import check_spacing_sum as audit
from check_spacing_sum import BRANCH, NS, points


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
                          if not name.startswith("bsd-spacing-sum/")}, audit.summary()["sources"])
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
        for n in ("byi_force", "byi_pair", "byi_band", "byi_top", "byi_extend", "byi_large",
                  "byi_rest", "byi_peak", "bk_interpolate", "bds_split", "bds_sparse", "BYiRun"):
            self.assertIn(NS+n, deps)
        for n in ("byi_late", "byi_layer", "byi_down", "byi_joint", "byh_together", "bxd_all",
                  "BUIndependent", "BUBSD", "BOFades", "BOThin", "BVLeft", "BVPick", "BPySteps"):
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
        from review_spacing_sum import check_order, statements
        found = set()
        for kind, name, location, statement in statements():
            if not location.startswith("bsd-spacing-sum/"):
                continue
            self.assertEqual(self.kinds[NS+name], "definition" if kind == "def" else kind)
            check_order(name, statement)
            found.add(NS+name)
        self.assertEqual(found, set(self.kinds))

    def test_premise_order(self):
        from review_spacing_sum import check_order, statements
        sources = {name: text for _, name, loc, text in statements()
                   if loc.startswith("bsd-spacing-sum/")}
        for name, old, new in [
                ("BYiRun", "IntrinsicSum Q d d b", "IntrinsicSum Q d e b"),
                ("BYiRun", "Within Q e o b m", "Within Q e o d m"),
                ("BYiPick", "BKAt Q e o F n s v", "BKAt Q e o F s n v"),
                ("BYiPick", "BOTotal Q e o F i u", "BOTotal Q e o F n u"),
                ("BYiPick", "BSpAvoid Q e o h s", "BSpAvoid Q e o s h"),
                ("BYiPick", "am_mul Q e o s x z", "am_mul Q e o s s z"),
                ("BYiFinite", "IntrinsicSum Q k j o", "IntrinsicSum Q k k o"),
                ("BYiFinite", "m m a", "m e a"),
                ("BYiLate", "∀ h v t", "∃ h v t"),
                ("BYiBound", "Within Q e o h t", "Within Q e o t h"),
                ("BYiBound", "∃ r,", "∀ r,"),
                ("BYiCore", "i G", "i H"),
                ("byi_joint", "i C F G", "i C F H"),
                ("byi_joint", "h) j", "h) i"),
                ("byi_down", "(bound : BYiBound Q e o F)", "")]:
            with self.subTest(test=name, mutation=old):
                self.assertIn(old, sources[name])
                with self.assertRaisesRegex(ValueError, "Changed"):
                    check_order(name, sources[name].replace(old, new))

    def test_observations(self):
        from review_spacing_sum import measurements
        run = measurements(self.data, NS+"BYiRun")
        needed = {"BYiPick", "BKAt", "BOTotal", "BSpAvoid", "Within", "BOScan"}
        self.assertTrue(needed <= run, needed - run)
        self.assertFalse(run.intersection({"BUFree", "BUIndependent", "BVLeft", "BVPick",
                                           "BOFades", "BOThin", "BYiBound", "BPySteps"}))

    def test_joint_uses_the_second_clause(self):
        from review_spacing_sum import measurements
        joint = measurements(self.data, NS+"byi_joint")
        self.assertTrue({"BUChain", "BUFree", "BPySteps", "BVPick", "BOFades", "BYiRun"} <= joint)
        self.assertNotIn("BYiBound", joint)
        self.assertIn("BYiBound", measurements(self.data, NS+"byi_layer"))
        self.assertIn(NS+"byi_layer", self.data[NS+"byi_joint"][3])
        self.assertIn(NS+"BYiBound", points.lock.closure(self.data, NS+"byi_joint"))
        self.assertIn("statement byi_joint BOFades BOThin BPySteps BUChain BUFree BVPick BYiRun\n",
                      (audit.SAVED / "review.txt").read_text())

    def test_target_references(self):
        from review_spacing_sum import target_references
        refs = dict(target_references(self.data))
        report = (audit.SAVED / "review.txt").read_text()
        for target, count in (("BUBSD", 25), ("BUClaim", 23), ("BUStep", 4)):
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

    def test_joint_review(self):
        from review_spacing_sum import same_row_mentions
        report = (audit.SAVED / "review.txt").read_text()
        for label, occurrences in same_row_mentions().items():
            self.assertIn(" ".join([label, str(len(occurrences)), *sorted(occurrences)]), report)
        for name in self.kinds:
            self.assertIn(name[len(NS):], report)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.script = run_path(str(audit.HERE / "readings.py"))
        cls.data = cls.script["observe"](-1, 1)

    def test_selected_spacings(self):
        # The finite interval need not meet the eventual density restriction.
        for limit, c in ((1, 1), (5, 2), (211, 8)):
            h = self.script["support"](limit)
            active = self.script["eligible"](h, 1000)
            for n in range(1, 1001):
                for k in (-3, 3):
                    self.script["check"](self.data, n, k, h, c, active)

    def test_exact_interpolation(self):
        for n in range(1, 1001):
            self.assertEqual(self.script["filtered"](self.data, n, 1), self.data[n][2])

    def test_opposite(self):
        cases = list(self.script["cases"]())
        self.assertEqual(len(cases), 456)
        self.assertIn((-1, 1, 211, 567, -7005, 3441, 46, [(293, 12650)]), cases)
        for _, _, _, n, u, v, m, run in cases:
            self.assertLessEqual(2*m*abs(v), n*n)
            self.assertLess(n*n, m*abs(u))
            self.assertGreater(self.script["score"](run), n*n)

    def test_two_spacings_same_grid(self):
        row, run, grids = self.script["same_grid"]()
        self.assertEqual(row, (892, 278, -2872, 342609, 1358))
        self.assertEqual(run, [(223, 186260), (673, 61160)])
        self.assertEqual(grids, [(223, 223, 0, 1), (673, 719, -46, -45)])
        n, m, u, w, v = row
        self.assertLessEqual(3*abs(u), n*n)
        self.assertGreater(3*abs(w), n*n)
        self.assertLessEqual(2*m*abs(v), n*n)
        self.assertGreater(m*abs(u), n*n)
        self.assertEqual(self.script["score"](run), 82696660)
        self.assertTrue(all(self.script["support"](211) % d == 0 for d in range(1, 212)))

    def test_doubling_is_required(self):
        h, k, n = 1, 1, 10
        consecutive = [(s, self.script["spacing"](self.data, n, s)) for s in (6, 7)]
        self.assertTrue(all(x > 0 for _, x in consecutive))
        with self.assertRaises(AssertionError):
            self.script["verify_run"](self.data, n, k, h, consecutive)

    def test_weight_matters(self):
        # At spacing 293 the unweighted term is too small for the conclusion.
        self.assertLess(12650, 567**2)
        self.assertGreater(293*12650, 567**2)
        self.assertEqual(self.script["best"]({2: 10, 3: 8, 4: 5, 8: 2}), 56)


if __name__ == "__main__":
    unittest.main()
