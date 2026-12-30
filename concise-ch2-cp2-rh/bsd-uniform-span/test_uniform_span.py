"""Check the uniform span comparison, dependency boundaries and original BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_uniform_span as audit
from check_uniform_span import BRANCH, NS, points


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
                          if not name.startswith("bsd-uniform-span/")}, audit.summary()["sources"])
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
        for n in ("bxw_copy", "bxw_bound", "bxw_extract", "bxw_drop", "BUIndependent", "BUFree"):
            self.assertIn(NS+n, deps)
        for n in ("BUBSD", "BLoResult", "BOFades", "BOThin", "BKrTogether", "BHwCut", "BLoChain"):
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
        from review_uniform_span import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BXw", "bxw_"))},
                             prior - {"bvu_direct", "bvu_return", "bvu_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-uniform-span/", report)

    def test_one_cutoff_before_any_old_marking(self):
        from review_uniform_span import bodies
        defs = bodies({"BXwRoom", "BXwGrid", "BXwGain", "BXwOne", "BXwRead"})
        room = " ".join(defs["BXwRoom"].split())
        grid = " ".join(defs["BXwGrid"].split())
        gain = " ".join(defs["BXwGain"].split())
        self.assertRegex(room, r"∀ y, BUSpan .*∀ k, rc_count .*∃ I, BVList .*∀ s, rc_count .*BVOutside .*BXwGrid .* k s p y C I")
        self.assertRegex(grid, r"∃ r l, BHwMax .*BHwLoss .* p l .*∀ i G, BORepeat .*∀ a F, .*BXwRead .* p i a F G")
        self.assertRegex(grid, r"IntrinsicSum Q k e m .*IntrinsicSum Q a e u .*am_mul Q e o m u n .*∃ b V, IntrinsicSum Q b e n .*Within Q e o b l")
        self.assertIn("BSrBlocks Q e o A B u C U I V", grid)
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BXwRead Q e o A B p i b V G", gain)
        self.assertIn("BCeFit Q e o A B p i a F (BOTotal Q e o G)", defs["BXwRead"])

    def test_strictness_on_the_same_challenger(self):
        from review_uniform_span import bodies
        defs = bodies({"BXwOne", "BXwGain"})
        for body in defs.values():
            self.assertIn("BUSpan Q e o A B C y z ∧ ¬ C z ∧ ¬ BUSpan Q e o A B C z y", body)
        single = " ".join(defs["BXwOne"].split())
        self.assertIn("¬ SameRow Q b o ∧ BXwRead Q e o A B p i b V G", single)
        self.assertIn("BUPoint Q e o A B z t → BUSpan", single)

    def test_no_external_or_numerical_shortcut(self):
        from review_uniform_span import bodies
        defs = bodies({"BXwCore", "BXwRoom", "BXwOne", "BXwGain", "BXwGrid", "BXwRead"})
        for body in defs.values():
            for dep in ("BOThin", "BOFades", "BUBSD", "BUClaim"):
                self.assertNotIn(dep, body)
        for name in ("BXwRoom", "BXwOne"):
            deps = points.lock.closure(self.data, NS+name)
            self.assertIn(NS+"BUSpan", deps)
            self.assertIn(NS+"BCeFit", deps)
            self.assertNotIn(NS+"BUFree", deps)
        self.assertIn("BVuResult Q e o K L ∧ BXwCore Q e o", bodies({"BXwResult"})["BXwResult"])

    def test_explicit_base_conditions(self):
        from review_uniform_span import zero_mentions, bodies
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


class FiniteReadings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.demo = run_path(str(audit.HERE / "readings.py"))

    def test_all_prefixes(self):
        for p in (17, 37, 101):
            for a in range(3):
                for k in range(3):
                    total, remaining, jumps, wide = self.demo["check"](a, k, p)
                    self.assertFalse(wide)
                    self.assertEqual(total-remaining, (a+1)*(k+1)-1)
                    self.assertEqual(jumps, tuple(p-total+i for i in range(5)))

    def test_wide_grid(self):
        self.assertEqual(self.demo["check"](0, 1, 9221), (9087, 9086, (134,135,136,137,138), True))

    def test_size_and_small_prime(self):
        self.assertEqual(self.demo["radius"](self.demo["marks"](2, 2)), 32472523)
        self.assertEqual(self.demo["check"](2, 2, 17), (24, 16, (-7,-6,-5,-4,-3), False))


if __name__ == "__main__":
    unittest.main()
