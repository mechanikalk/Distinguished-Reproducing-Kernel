"""Check the two gains on one original grid."""
import gzip
import json
import unittest
from runpy import run_path

import check_grid_gains as audit
from check_grid_gains import BRANCH, NS, points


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
                          if not name.startswith("bsd-grid-gains/")}, audit.summary()["sources"])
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
        for n in ("byg_scale", "byg_rank", "byg_recover", "byg_supply", "byg_count",
                  "byg_force", "byg_rigid", "bpo_order", "bsr_copy", "bye_end", "BUIndependent",
                  "byg_fixed", "byg_plain", "byg_transfer"):
            self.assertIn(NS+n, deps)
        for n in ("bye_joint", "bye_rank", "byf_all", "byf_pair", "BUBSD", "BOFades", "BOThin"):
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
        from review_grid_gains import check_order, statements
        found = set()
        for kind, name, location, statement in statements():
            if not location.startswith("bsd-grid-gains/"):
                continue
            self.assertEqual(self.kinds[NS+name], "definition" if kind == "def" else kind)
            check_order(name, statement)
            found.add(NS+name)
        self.assertEqual(found, set(self.kinds))

    def test_premise_order(self):
        from review_grid_gains import check_order, statements
        sources = {name: text for _, name, loc, text in statements()
                   if loc.startswith("bsd-grid-gains/")}
        for name, old, new in [
                ("byg_fixed", "j H p m r c", "j H p m r n"),
                ("byg_plain", "→ IntrinsicSum Q n k d", "→ Within Q e o n c → IntrinsicSum Q n k d"),
                ("byg_transfer", "j H test", "j H otherTest"),
                ("BYgDemo", "x z k l", "x u k l"),
                ("BYgDemo", "∀ u, ¬", "∃ u, ¬"),
                ("BYgGrid", "BOTotal Q e o G", "BOTotal Q e o F"),
                ("BYgGrid", "IntrinsicSum Q c v t", "IntrinsicSum Q c v i"),
                ("BYgGain", "Within Q e o n c", "Smaller Q e o n c"),
                ("BYgOften", "Within Q e o b r", "Within Q e o b p"),
                ("BYgPair", "c l H", "c k H"),
                ("BYgPair", "SameRow Q z a", "SameRow Q y a"),
                ("BYgStep", "∃ z, BYgOften", "BYgOften"),
                ("BYgLate", "∀ i G", "∃ i G"),
                ("byg_rank", "h i G n C", "h i G i C"),
                ("byg_rank", " ↔ ", " → ")]:
            with self.subTest(test=name, mutation=old):
                self.assertIn(old, sources[name])
                with self.assertRaisesRegex(ValueError, "Changed"):
                    check_order(name, sources[name].replace(old, new))

    def test_grid_condition(self):
        from review_grid_gains import measurements
        step = measurements(self.data, NS+"BYgStep")
        needed = {"BYePoint", "BZkRead", "BCeList", "BGdJump", "BOTotal", "BYgGrid",
                  "BYgOften", "BYgGain", "BYgPack", "BYgPair", "BHwMax", "CountRead"}
        self.assertTrue(needed <= step, needed - step)
        self.assertFalse(step.intersection({"BUFree", "BUPoint", "BUSpan", "BVPick", "BOThin",
                                            "BOFades", "BUChain", "BYgLate", "BZkStep", "BUIndependent"}))

    def test_joint_review(self):
        from review_grid_gains import same_row_mentions
        report = (audit.SAVED / "review.txt").read_text()
        for label, occurrences in same_row_mentions().items():
            self.assertIn(" ".join([label, str(len(occurrences)), *sorted(occurrences)]), report)
        for name in self.kinds:
            self.assertIn(name[len(NS):], report)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.script = run_path(str(audit.HERE / "readings.py"))
        cls.steady, cls.transient = cls.script["check"]()

    def test_gains_at_small_radii(self):
        self.assertEqual(len(self.steady), 4)
        for _, p, c, jumps in self.steady:
            self.assertEqual([p+i-d for i, d in enumerate(jumps)], [c]*5)

    def test_gain_disappears(self):
        self.assertEqual([(r, a, b) for r, _, _, a, b in self.transient],
                         [(23, 4, 8), (24, 10, 10)])

    def test_ceiling_is_inclusive(self):
        for c in range(10):
            full = set(range(c+1))
            self.assertFalse(self.script["gain"](full, full, c, 1))
            # Omitting precisely the terminal case would give a false positive.
            self.assertTrue(all(n+1 in full for n in full if n < c))


if __name__ == "__main__":
    unittest.main()
