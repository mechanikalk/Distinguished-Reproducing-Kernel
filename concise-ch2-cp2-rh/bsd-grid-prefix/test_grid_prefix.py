"""Check simultaneous readings, independence and square growth on the original row."""
import gzip
import json
import unittest
from runpy import run_path

import check_grid_prefix as audit
from check_grid_prefix import BRANCH, NS, points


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
                          if not name.startswith("bsd-grid-prefix/")}, audit.summary()["sources"])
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
        for n in ("bye_scan", "bye_step", "bye_end", "bye_rank", "bye_window", "bye_pins",
                  "bye_joint", "bye_half", "bye_close", "bye_compare", "bye_change", "bzk_step",
                  "BYeSpan", "BUCoeff", "BOTotal", "CountRead", "BBHit", "BViRead",
                  "BUIndependent", "BOFades", "BOThin"):
            self.assertIn(NS+n, deps)
        for n in ("byd_joint", "byd_count", "byd_seeds", "byd_core", "byc_joint", "BMvRead", "BUBSD"):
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

    def test_joint_review_coverage(self):
        from review_grid_prefix import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BYe", "bye_"))},
                             prior - {"byd_direct", "byd_return", "byd_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BYe", "bye_"))}
            self.assertIn("BClPair", now[("BUIndependent", right)])
            self.assertEqual(additions, {"BYeCompare"})

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-grid-prefix/", report)

    def test_common_definitions(self):
        from review_grid_prefix import common
        left, right, _ = common(self.data)
        self.assertEqual({n for n in left & right if n.startswith(NS + "BU")}, {NS + "BUError"})
        self.assertIn(NS + "BUFree", left - right)
        self.assertIn(NS + "BUCount", right - left)
        # A spurious reference from the count into the chain changes the overlap.
        self.data[NS+"BUCount"][3].append(NS+"BUChain")
        with self.assertRaisesRegex(ValueError, "Changed common definitions"):
            common(self.data)

    def test_quantifier_order(self):
        from review_grid_prefix import bodies
        defs = bodies({"BYeCore", "BYeJoint", "BYeCompare", "BYeGrid", "BYeSpan", "BYeClose"})

        def ordered(name, *pieces):
            s = " ".join(defs[name].split())
            for part in pieces:
                self.assertIn(part, s)
                s = s.partition(part)[2]

        ordered("BYeCore", "∀ A B h", "∀ p", "∃ T m", "RRReads Q e m T",
                "BYeGrid Q e o f K L A B h p m", "∀ U n", "RRReads Q e n U",
                "SameRow Q m n", "BYeGrid Q e o f K L A B h p n",
                "∀ i C", "BUChain Q e o A B i C", "∃ S", "∀ z", "∀ x", "BUFree Q e o A B C x",
                "∀ i", "BUIndependent Q e o A B i", "∀ i G", "BORepeat Q e o (BUCoeff Q e o A B h) i G",
                "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BViRead Q e o G")
        ordered("BYeJoint", "∀ C z", "BUFree Q e o A B C z", "∃ x u",
                "¬ BUSpan Q e o A B C u x", "∀ i G", "∀ d", "BVOutside Q e o (fun p",
                "∀ m", "∃ t s a k", "BYeColumn Q e o A B p m x t", "BYeColumn Q e o A B p m u s",
                "BSmSize Q e o (BOScan Q e o G o) p a", "am_mul Q e o d a k",
                "BYeCompare Q e o f K L A B h p t s k", "∀ b r l", "IntrinsicSum Q b b r",
                "IntrinsicSum Q r r l", "Within Q e o l m", "BYeCompare Q e o f K L A B h p t s b")
        ordered("BYeSpan", "∃ r", "∀ p T m", "BCeWide Q e o r p", "RRReads Q e m T",
                "BYePoint Q e o p m (BBHit Q e o f K L A B p)")
        ordered("BYeGrid", "∀ t", "CountRead Q e o (BBHit Q e o f K L A B p) t c s",
                "∀ r", "∀ C t", "BYePoint Q e o p m", "∀ c s",
                "CountRead Q e o (BBHit Q e o f K L A B p) m c s", "∀ i G r",
                "BGdJump Q e o (BOTotal Q e o G) p v ↔ IntrinsicSum Q c v r")
        ordered("BYeClose", "F n a x", "F t b y", "G n c u", "G t d v", "Q u i x",
                "Q v j y", "Box Q e o i k", "Box Q e o j k")
        ordered("BYeCompare", "∀ E J", "BGdRange Q e o p E", "BGdRange Q e o p J",
                "matchBoth ↔ SameRow Q A E ∧ SameRow Q B J", "matchBoth → ∀ g",
                "∀ i j G I", "BGdJump Q e o (BOTotal Q e o G) p v",
                "BGdJump Q e o (BOTotal Q e o I) p v", "SameRow Q i j",
                "BOTotal Q e o G n y ↔ BOTotal Q e o I n y", "BUIndependent", "BOFades")

    def test_no_rank_premise_or_deletion(self):
        from review_grid_prefix import bodies, check_prefix_rank, dependency_path
        sig = bodies({"bye_rank"}, theorems=True)["bye_rank"]
        check_prefix_rank(sig)
        for change in ("(extra : BOFades Q e o G i)", "(mark : BVPick Q e o A B i C F)"):
            with self.assertRaisesRegex(ValueError, "unmarked"):
                check_prefix_rank(sig.replace("(hh :", change+" (hh :"))
        for name in audit.NO_MARK:
            self.assertFalse(dependency_path(self.data, "BYeCore", name))
        # A covering lemma in the old span proof was specialized to an empty list.
        self.assertTrue(dependency_path(self.data, "bye_rank", "BVInsert"))
        self.assertFalse(dependency_path(self.data, "bye_span", "BVInsert"))

    def test_literal_review(self):
        from review_grid_prefix import same_row_mentions
        groups = same_row_mentions()
        self.assertEqual(groups["Direct equivalence of independence and fading on that coefficient"],
                         {"BUClaim"})
        self.assertIn("BUStep", groups["Depth zero on the original coefficient"])
        pair = groups["Independence and fading with matching depth names on the original coefficient"]
        self.assertTrue({"BYeCore", "BYeCompare"} <= pair)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sample = run_path(str(audit.HERE / "readings.py"))

    def test_unchanged_prefixes(self):
        f = self.sample
        for p in (17, 19, 23, 37, 43):
            indices = f["hits"](0, 8, p)
            for t in f["high"](p):
                self.assertGreaterEqual(2*(t-1), p*p)
                a, x = f["prefix"](indices, t-1)
                b, y = f["prefix"](indices, t)
                self.assertEqual((b-a, y-x), (1, t))
            self.assertEqual(len(indices)+1, f["base"]["count"](0, 8, p))
            for i, _, _, jump, entry in f["changes"](p):
                self.assertEqual(jump, entry)
                self.assertEqual(len(indices)+jump, p+i)

    def test_terminal_collision_and_prefix_separation(self):
        f = self.sample
        terminal, ts, samples, equal, close, best = f["readings"]()
        self.assertEqual(terminal, (27, 16899))
        self.assertEqual(ts, (1260, 1285))
        self.assertEqual(samples, [13085, 14345, 15614, 16899])
        self.assertEqual(equal, [(0, 8), (0, 14)])
        self.assertEqual(close, [(0, 8)])
        self.assertGreater(4*best[0], 37**2)
        self.assertEqual(best, (972, -8, 13))

    def test_only_a_single_prime(self):
        f = self.sample
        # Matching the last pair at 37 does not give the same coefficients.
        self.assertNotEqual(f["base"]["coefficients"](0, 8), f["base"]["coefficients"](0, 14))


if __name__ == "__main__":
    unittest.main()
