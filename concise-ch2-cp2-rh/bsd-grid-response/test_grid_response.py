"""Check fixed cutoffs, signs, shared witnesses and proof dependencies."""
import gzip
import json
import unittest
from runpy import run_path

import check_grid_response as audit
from check_grid_response import BRANCH, NS, points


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
                          if not name.startswith("bsd-grid-response/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byp_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byp_rank", "BYpSpan", "BYpQuiet", "byp_joint",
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
        self.data[audit.ENTRY][3].remove(NS+"byo_core")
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

    def test_same_row_clauses(self):
        from review_grid_response import same_row_mentions, target_references, measurements
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("BYpEmpty", groups[-2] - groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        self.assertIn("BYoJoint", {r[1] for r in refs["BYoFailure"]})
        self.assertIn("BYnJoint", {r[1] for r in refs["BYnMarked"]})
        self.assertNotIn("BOFades", measurements(self.data, NS+"BYnMarked"))
        self.assertNotIn("BUIndependent", measurements(self.data, NS+"BYnJoint"))

    def test_endpoint_and_exact_difference(self):
        from review_grid_response import bodies
        d = {n: " ".join(v.split()) for n, v in bodies({"BYpRead", "BYpHit", "BYpQuiet"}).items()}
        self.assertIn("IntrinsicSum Q r e p ∧ am_mul Q e o p a b ∧ IntrinsicSum Q b r N", d["BYpRead"])
        self.assertIn("am_mul Q e o a a k ∧ BMvRead Q e o A B p i F G N v", d["BYpRead"])
        self.assertIn("BMvRead Q e o A B p i (BVInsert Q F x y) G N v ∧ IntrinsicSum Q v δ u ∧ ¬ Box Q e o δ k", d["BYpHit"])
        self.assertLess(d["BYpQuiet"].index("∃ b,"), d["BYpQuiet"].index("∀ a N v k,"))
        self.assertIn("BYpRead Q e o A B p i F G a N v k → ∀ x y, ¬ BYpHit Q e o A B p i F G N v k x y", d["BYpQuiet"])

    def test_order_and_same_layer(self):
        from review_grid_response import bodies
        d = {n: " ".join(v.split()) for n, v in bodies({"BYpSpan", "BYpAcross", "BYpJoint", "BYpEmpty"}).items()}
        for n in ("BYpSpan", "BYpAcross"):
            positions = [d[n].index(token) for token in (
                "∀ n,", "∃ a", "BVOutside", "∃ N v k", "BYpRead Q e o A B p i F G a N v k",
                "BZkRead Q e o r", "F x y ∨ BYpHit Q e o A B p i F G N v k x y")]
            self.assertEqual(positions, sorted(positions))
        self.assertIn("BYpGrowth Q e o q G l ∧ ∀ j C F, BVPick Q e o A B j C F", d["BYpJoint"])
        self.assertIn("BZkStep Q (BYpSpan Q e o A B i F G) T x ↔ BULive Q e o A B x ∧ BUFree Q e o A B C x", d["BYpJoint"])
        self.assertIn("∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧ (BUIndependent Q e o A B i ↔ ∃ T, BZkChain Q e o (BYpSpan Q e o A B i (fun _ _ => False) G) i T) ∧ (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BVOutside Q e o (fun p => BYpQuiet Q e o A B p i (fun _ _ => False) G))", d["BYpEmpty"])

    def test_size_and_cutoff(self):
        from review_grid_response import bodies
        d = {n: " ".join(v.split()) for n, v in bodies({"BYpGrowth", "BYpCutoff"}).items()}
        self.assertIn("BOTotal Q e o G a u ∧ ¬ Box Q e o u k ∧ am_mul Q e o R n l ∧ rpow_at Q e o p j d ∧ Within Q e o d l", d["BYpGrowth"])
        self.assertIn("SameRow Q a d ∨ IntrinsicSum Q a e d ∨ ∃ b, IntrinsicSum Q a e b ∧ IntrinsicSum Q b e d", d["BYpGrowth"])
        self.assertIn("BVOutside Q e o (fun p => ∀ n k m b d t,", d["BYpCutoff"])
        self.assertIn("am_mul Q e o k k m → Within Q e o m n → am_mul Q e o l n b → am_mul Q e o b b d → am_mul Q e o p k t → Within Q e o d t", d["BYpCutoff"])
        self.assertIn("Within Q e o n a ∧ Within Q e o a b ∧ BYpRead Q e o A B p i F G a N v r ∧ BYpHit Q e o A B p i F G N v r x y", d["BYpCutoff"])

    def test_finite_readings(self):
        from contextlib import redirect_stdout
        from io import StringIO
        sample = StringIO()
        with redirect_stdout(sample):
            run_path(str(audit.HERE / "readings.py"), run_name="__main__")
        self.assertEqual(sample.getvalue(), (audit.SAVED / "readings.txt").read_text())
        self.assertIn("160 interval witnesses", sample.getvalue())
        for row in ("delta=25 threshold=25 hit=False", "delta=75 threshold=25 hit=True",
                    "delta=-535 threshold=529 hit=True", "delta=470 threshold=529 hit=False"):
            self.assertIn(row, sample.getvalue())
        self.assertIn("18675 insertions", sample.getvalue())


if __name__ == "__main__":
    unittest.main()
