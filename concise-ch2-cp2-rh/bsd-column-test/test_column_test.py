"""Check the prime column tests, dependency boundaries and original BSD question."""
import gzip
import json
import unittest
from runpy import run_path

import check_column_test as audit
from check_column_test import BRANCH, NS, points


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
                          if not name.startswith("bsd-column-test/")}, audit.summary()["sources"])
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
        for n in ("bxq_test", "bxq_bound", "bxq_grid", "bxq_link", "bxq_transfer", "bxq_joint"):
            self.assertIn(NS+n, deps)
        for n in ("BUIndependent", "BUFree", "BUBSD", "BLoResult", "BOFades", "BOThin", "BKrTogether", "BHwCut", "BLoChain"):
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
        from review_column_test import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BXq", "bxq_"))},
                             prior - {"bxw_direct", "bxw_return", "bxw_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BXq", "bxq_"))}
            self.assertEqual(additions, {"BXqTogether"})

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-column-test/", report)

    def test_same_entry_and_cutoff(self):
        from review_column_test import bodies
        defs = bodies({"BXqGrid", "BXqFirst", "BXqLink", "BXqWitness"})
        grid = " ".join(defs["BXqGrid"].split())
        self.assertIn("CountRead Q e o (BUHit Q e o A B p) m c k ∧ IntrinsicSum Q c a p ∧ "
                      "BUCoeff Q e o A B h p a", grid)
        self.assertIn("IntrinsicSum Q e e n ∧ IntrinsicSum Q n n q ∧ am_mul Q e o a a b ∧ "
                      "am_mul Q e o q p t ∧ am_mul Q e o q b l ∧ IntrinsicSum Q l e i ∧ "
                      "IntrinsicSum Q i e j", grid)
        self.assertIn("p ↔ Smaller Q e o a o ∨ Smaller Q e o b t", grid)
        self.assertIn("p ↔ BXqFirst Q e o (BUCoeff Q e o A B h) p j", grid)
        self.assertIn("rpow_at Q e o p j d ∧ F d x ∧ Smaller Q e o x o ∧ BLjClear Q e o F p k",
                      defs["BXqFirst"])
        self.assertIn("BXqFirst Q e o F p a → BXqFirst Q e o G p b", defs["BXqLink"])
        self.assertIn("∀ i G, BORepeat Q e o F i G → Within Q e o i E", defs["BXqLink"])
        hit = " ".join(defs["BXqWitness"].split())
        self.assertEqual(hit.count("∃"), 1)
        self.assertIn("∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h", hit)
        self.assertIn("BSpRed Q e o (BUCoeff Q e o A B h) p ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p", hit)

    def test_fixed_constant_before_endpoint(self):
        from review_column_test import bodies
        move = " ".join(bodies({"bxq_transfer"}, theorems=True)["bxq_transfer"].split())
        self.assertIn("∃ l, rc_count Q e o l ∧ ∀ N, BXqBudget Q e o (BUCoeff Q e o A B h) N k → "
                      "BXqBudget Q e o (BSpRough Q e o b (BUCoeff Q e o A B h)) N l", move)

    def test_original_signed_total(self):
        from review_column_test import bodies
        defs = bodies({"BXqCore", "BXqSpike", "BXqResult"})
        core = " ".join(defs["BXqCore"].split())
        self.assertIn("∀ k a, rc_count Q e o k → rc_count Q e o a → BXqWitness Q e o A B h E t ∨ "
                      "BXqSpike Q e o (BUCoeff Q e o A B h) k a", core)
        self.assertIn("BEAfter Q e o (BUCoeff Q e o A B h) e k → BXqWitness Q e o A B h E t", core)
        self.assertIn("Within Q e o a n ∧ BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ "
                      "am_mul Q e o k r v ∧ ¬ Box Q e o x v", " ".join(defs["BXqSpike"].split()))
        self.assertIn("BXwResult Q e o K L ∧ BXqCore Q e o", defs["BXqResult"])

    def test_strict_grid_and_sign_on_one_prime(self):
        from review_column_test import bodies
        defs = bodies({"BXqSupply", "BXqSpan", "BXqTogether"})
        span = " ".join(defs["BXqSpan"].split())
        self.assertRegex(span, r"∀ y, BUSpan .*∀ k, rc_count .*∃ I, BVList .*BPoOrder .*∀ s E t, rc_count .*∃ p, CountPrime")
        self.assertIn("BXwGrid Q e o A B h d k s p y C I ∧ BXqGrid Q e o A B h p ∧ "
                      "BXqLink Q e o (BUCoeff Q e o A B h) E p ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p", span)
        self.assertIn("∀ t, rc_count Q e o t → ¬ SameRow Q t o → ∃ p, CountPrime Q e o p ∧ "
                      "¬ CountDvd Q e o p t ∧ BSpRed Q e o F p", " ".join(defs["BXqSupply"].split()))
        rank = " ".join(defs["BXqTogether"].split())
        self.assertIn("BXqSpan Q e o A B h d C x) ↔ BUIndependent Q e o A B i ∧ "
                      "BXqSupply Q e o (BUCoeff Q e o A B h)", rank)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) s → BXqSupply Q e o (BUCoeff Q e o A B h)", rank)

    def test_explicit_base_conditions(self):
        from review_column_test import zero_mentions, bodies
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

class Examples(unittest.TestCase):
    def test_grid_and_synthetic_inputs(self):
        import io
        from contextlib import redirect_stdout
        with redirect_stdout(io.StringIO()) as out:
            run_path(str(audit.HERE / "readings.py"), run_name="__main__")
        sample = out.getvalue()
        self.assertIn("a=0  first negative=2  cutoff=2", sample)
        self.assertIn("a=4  first negative=6  cutoff=66", sample)
        self.assertIn("Synthetic recurrence inputs", sample)
        self.assertIn("p=7  a=6  first negative=none through cutoff", sample)


if __name__ == "__main__":
    unittest.main()
