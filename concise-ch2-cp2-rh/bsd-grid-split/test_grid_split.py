"""Check the two grid readings and the common signed endpoint."""
import gzip
import json
import unittest
from runpy import run_path

import check_grid_split as audit
from check_grid_split import BRANCH, NS, points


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
                          if not name.startswith("bsd-grid-split/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byj_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byj_inside", "byj_layer", "byj_pair", "byj_start", "byj_small", "byj_joint",
                  "BUIndependent", "BUBSD", "BOFades", "BOThin", "BUFree", "BVPick"):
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
        from review_grid_split import check_order, statements
        found = set()
        for kind, name, location, statement in statements():
            if not location.startswith("bsd-grid-split/"):
                continue
            self.assertEqual(self.kinds[NS+name], "definition" if kind == "def" else kind)
            check_order(name, statement)
            found.add(NS+name)
        self.assertEqual(found, set(self.kinds))

    def test_premise_order(self):
        from review_grid_split import check_order, statements
        sources = {name: text for _, name, loc, text in statements()
                   if loc.startswith("bsd-grid-split/")}
        for name, old, new in [
                ("BYjCut", "am_mul Q e o j a d", "am_mul Q e o j n d"),
                ("BYjCut", "Within Q e o n z", "Within Q e o z n"),
                ("BYjRange", "∀ n r v x s", "∃ n r v x s"),
                ("BYjWeight", "am_mul Q e o p p l", "am_mul Q e o p e l"),
                ("BYjTogether", "∀ n s F x v", "∃ n s F x v"),
                ("BYjTogether", "BODiv Q e o G", "BODiv Q e o F"),
                ("BYjSmall", "BYjRest Q e o s F", "BYjRest Q e o n F"),
                ("BYjInside", "∃ r a", "∀ r a"),
                ("BYjInside", "CountDvd Q e o p d", "CountDvd Q e o p n"),
                ("BYjLayer", "h) j", "h) i"),
                ("BYjMark", "BVCell Q e o p x y t", "BVCell Q e o p y x t"),
                ("BYjCell", "IntrinsicSum Q t d z", "IntrinsicSum Q t d m"),
                ("BYjObserved", "t x y", "h x y"),
                ("BYjTwo", "h t F G z v", "h u F G z v"),
                ("BYjTwo", "t z v", "t x y"),
                ("BYjPair", "C z ∧", ""),
                ("BYjStart", "¬ BUFree", "BUFree"),
                ("byj_layer", "i G", "j G"),
                ("byj_picked", "i C F", "i C H"),
                ("byj_pair", "C x", "C z"),
                ("BYjResult", "∀ i G", "∃ i G")]:
            with self.subTest(test=name, mutation=old):
                self.assertIn(old, sources[name])
                with self.assertRaisesRegex(ValueError, "Changed"):
                    check_order(name, sources[name].replace(old, new))

    def test_observations(self):
        from review_grid_split import measurements
        core = measurements(self.data, audit.CORE_ENTRY)
        needed = {"BYjRange", "BYjWeight", "BYjRest", "BUCoeff", "BORepeat", "BOTotal", "CountRead"}
        self.assertTrue(needed <= core, needed - core)
        self.assertFalse(core.intersection({"BUFree", "BUIndependent", "BVPick", "BOFades", "BOThin"}))
        layer = measurements(self.data, NS+"byj_layer")
        self.assertTrue({"BYjInside", "BUCoeff", "BOFades", "BYjSmall", "BORepeat"} <= layer)
        self.assertNotIn("BUFree", layer)

    def test_common_prime_support(self):
        from review_grid_split import measurements
        needed = {"BUFree", "BYjObserved", "BYjMark", "BYjSmall", "BYjCell", "BOThin", "BYjTwo"}
        for n, observation in (("byj_pair", "BYjPair"), ("byj_start", "BYjStart")):
            statement = measurements(self.data, NS+observation)
            self.assertTrue(needed <= statement, needed - statement)
            self.assertNotIn("BOFades", statement)
            self.assertIn(NS+"byj_two", self.data[NS+n][3])
        self.assertIn(NS+"ba_alternative", self.data[NS+"byj_pair"][3])
        self.assertNotIn(NS+"ba_alternative", self.data[NS+"byj_start"][3])

    def test_target_references(self):
        from review_grid_split import target_references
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
        from review_grid_split import measurements, target_references
        uses = dict(target_references(self.data))["BUAdvance"]
        linked = {n for kind, n, _, _ in uses if kind == "theorem" and
                  measurements(self.data, NS+n) & {"BOThin", "BOFades"}}
        self.assertEqual(linked, {"bcn_marks", "bcn_sample", "bop_slice", "bsp_span"})

    def test_joint_review(self):
        from review_grid_split import same_row_mentions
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

    def test_same_grid(self):
        self.assertEqual(self.script["removal"](self.rows),
                         [(10, 634, 35, 87), (10, 659, 10, 112)])
        for p in (5, 7, 13, 17, 31):
            self.script["removal"](self.rows, p)

    def test_splits(self):
        for g, h in zip(self.rows, self.rows[1:]):
            for n in (1, 2, 3, 11, 49, 121, 221, 512, 999, 1000):
                for m in (1, 2, 7):
                    a, b = [self.script["splits"](g, h, mark, n, m) for mark in self.script["MARKS"]]
                    self.assertEqual(a[:3] + a[5:], b[:3] + b[5:])
                    self.assertEqual(a[3] - b[3], b[4] - a[4])
                    self.assertLessEqual(a[-1], n*n)
        a, b = [self.script["splits"](*self.rows[:2], mark, 1000, 1) for mark in self.script["MARKS"]]
        self.assertEqual(a, (1, 410, -13222, -21132980258, 7910980258, -41217, 27995, 27995))
        self.assertEqual(b[3:5], (-13262544032, 40544032))


if __name__ == "__main__":
    unittest.main()
