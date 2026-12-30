"""Check the signed and absolute readings on one interval."""
import gzip
import json
import unittest
from runpy import run_path

import check_joint_window as audit
from check_joint_window import BRANCH, NS, points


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
                          if not name.startswith("bsd-joint-window/")}, audit.summary()["sources"])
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
        for n in ("byh_sides", "byh_orient", "byh_pulse", "byh_accum", "byh_push",
                  "byh_sample", "byh_window", "bmd_double", "bcl_witness", "bcv_first",
                  "byb_sign_jump", "byf_lower", "bk_transfer"):
            self.assertIn(NS+n, deps)
        for n in ("byh_down", "byh_together", "byf_small", "byf_all", "byg_rank", "byf_pair",
                  "BUIndependent", "BUBSD", "BOFades", "BOThin"):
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
        from review_joint_window import check_order, statements
        found = set()
        for kind, name, location, statement in statements():
            if not location.startswith("bsd-joint-window/"):
                continue
            self.assertEqual(self.kinds[NS+name], "definition" if kind == "def" else kind)
            check_order(name, statement)
            found.add(NS+name)
        self.assertEqual(found, set(self.kinds))

    def test_premise_order(self):
        from review_joint_window import check_order, statements
        sources = {name: text for _, name, loc, text in statements()
                   if loc.startswith("bsd-joint-window/")}
        for name, old, new in [
                ("BYhWindow", "Within Q e o n x", "Within Q e o b x"),
                ("BYhWindow", "Box Q e o y v ∧ Box", "Box Q e o y v ∨ Box"),
                ("BYhHit", "Box Q e o x s", "Box Q e o x v"),
                ("BYhTogether", "BOTotal Q e o H x t", "BOTotal Q e o H n t"),
                ("BYhSample", "k s t", "n s t"),
                ("BYhPulse", "Within Q e o a i", "Within Q e o i a"),
                ("byh_sides", "∃ j H k", "∀ j H k"),
                ("byh_orient", "H p (BYhHit Q e o G m b)", "H p (BYhHit Q e o H m b)"),
                ("byh_sample", "Smaller Q e o i j", "Within Q e o i j"),
                ("byh_down", "h) j", "h) i"),
                ("byh_together", "BYhTogether Q e o G H", "BYhTogether Q e o H G")]:
            with self.subTest(test=name, mutation=old):
                self.assertIn(old, sources[name])
                with self.assertRaisesRegex(ValueError, "Changed"):
                    check_order(name, sources[name].replace(old, new))

    def test_observations(self):
        from review_joint_window import measurements
        window = measurements(self.data, NS+"BYhWindow")
        needed = {"BOTotal", "BSmSize", "Box", "Within", "BOScan"}
        self.assertTrue(needed <= window, needed - window)
        self.assertFalse(window.intersection({"BUFree", "BUIndependent", "BVLeft", "BVPick",
                                              "BOFades", "BOThin", "BYhHit", "BVMarked"}))

    def test_joint_review(self):
        from review_joint_window import same_row_mentions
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

    def test_different_bounds(self):
        self.assertEqual(self.script["tests"](self.data, 127, 300), (False, True, True))
        self.assertEqual(self.script["tests"](self.data, 1000, 300), (True, False, True))

    def test_interval(self):
        self.assertEqual(self.script["longest"](self.data, 100, 300), (234, 243))
        self.assertEqual(self.script["longest"](self.data, 100, 100), (641, 1000))
        for n in range(233, 245):
            self.assertEqual(all(self.script["tests"](self.data, n, 300)), 234 <= n <= 243)

    def test_spacing(self):
        for n in range(1, len(self.data)):
            self.assertEqual(sum(self.script["spacing"](self.data, n, s)
                                 for s in range(1, n+1)), self.data[n][2])

    def test_shifted_band(self):
        for a in range(1, 41):
            for n in range(4*a, 501):
                for y in range(1+n//(4*a)):
                    self.assertTrue(self.script["band"](a, n, y))
        with self.assertRaises(ValueError):
            self.script["band"](3, 13, 2)


if __name__ == "__main__":
    unittest.main()
