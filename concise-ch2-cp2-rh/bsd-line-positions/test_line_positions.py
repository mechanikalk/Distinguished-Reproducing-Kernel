"""Check line incidence and the simultaneous constraints and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_line_positions as audit
from check_line_positions import BRANCH, NS, points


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
                          if not name.startswith("bsd-line-positions/")}, audit.summary()["sources"])
        self.assertEqual({NS+info[0] for info in self.kernel[2]}, self.kinds.keys())
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        points.check_routes(self.data, scopes, BRANCH)
        points.lock.validate(self.data, self.args, [audit.ENTRY])
        self.assertEqual(self.kinds.keys() - scopes[audit.ENTRY], {audit.MODEL})
        self.assertEqual(len(self.args), self.summary["recorded_theorems"])
        self.assertEqual(len(scopes[audit.ENTRY] & self.args.keys()), self.summary["general_theorems"])
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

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
        self.data[NS+"blo_result"][3].remove(NS+"bfr_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bfr_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bfr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_line_positions import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        earlier = compare(index(audit.supplier.SAVED))
        self.assertEqual(compare(self.data), earlier)
        self.assertIn("bzk_rank", earlier[("BUIndependent", "BOFades")])

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-line-positions/", report)

    def test_same_grid_all_three_occurrences(self):
        from review_line_positions import bodies
        terms = bodies({"BLoHit", "BLoLine", "BLoBalance", "BLoDrop"})
        self.assertIn("BVAt Q e o p t y ∧ BSqAt Q e o A B m q v e p n l", terms["BLoHit"])
        self.assertIn("IntrinsicSum Q l d σ", terms["BLoHit"])
        self.assertIn("IntrinsicSum Q k e c ∧ IntrinsicSum Q t d σ", terms["BLoDrop"])
        for name, occurrence in (("BLoLine", "BLoHit Q e o A B r m q v p n σ G a b"),
                                 ("BLoBalance", "BLoDrop Q e o A B r p c σ a b")):
            body = " ".join(terms[name].split())
            self.assertIn("BARead Q e o A B p (fun _ _ => False) c σ", body)
            for suffix in (" x d", " y l", " z k"):
                self.assertEqual(body.count(occurrence + suffix), 1)
            self.assertIn("IntrinsicSum Q d l u ∧ IntrinsicSum Q u k t", body)
            self.assertIn("IntrinsicSum Q α γ δ ∧ BVAt Q e o p δ t", body)
            self.assertNotIn("IntrinsicSum Q x y", body)
            self.assertNotIn("SameRow", body)

    def test_free_step_and_fixed_positions(self):
        from review_line_positions import bodies
        terms = bodies({"blo_free", "blo_direction", "blo_exact"}, theorems=True)
        free = " ".join(terms["blo_free"].split())
        self.assertIn("(C y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧ BULine Q e o A B x y z", free)
        exact = " ".join(terms["blo_exact"].split())
        self.assertIn("BLoLine Q e o A B r m q v p n G a b x y z ↔ BSqFace", exact)
        self.assertEqual(exact.count("BZkOn Q e o r (BUPoint Q e o A B) a b"), 3)
        d = terms["blo_direction"]
        self.assertLess(d.index("∃ y z r a b"), d.index("BVOutside"))
        self.assertLess(d.index("BVOutside"), d.index("∀ i G j m"))
        self.assertIn("BLoTail Q e o A B h i j r m G a b x y z", d)
        chain = bodies({"BLoChain"})["BLoChain"]
        self.assertIn("BUFree Q e o A B H x", chain)
        self.assertIn("BLoAt Q e o A B h r p a b x y z", chain)

    def test_signed_coefficients_and_quantifier_order(self):
        from review_line_positions import bodies
        terms = bodies({"BLoAt", "BLoTail", "BSqAt"})
        at = " ".join(terms["BLoAt"].split())
        self.assertIn("BUCount Q e o A B p N → am_mul Q e o N q u", at)
        self.assertIn("BLoLine Q e o A B r m q v p n G a b x y z ↔ BSqCheck Q e o m v u n", at)
        mask = "BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)"
        self.assertIn(mask, at)
        self.assertIn(mask, terms["BSqAt"])
        tail = terms["BLoTail"]
        self.assertLess(tail.index("∀ t,"), tail.index("∃ p,"))
        self.assertLess(tail.index("∃ p,"), tail.index("∃ g q v c,"))
        self.assertLess(tail.index("∃ g q v c,"), tail.index("∀ d n,"))
        self.assertIn("Within Q e o c d", tail)
        self.assertIn("am_mul Q e o d d n → BLoLine", tail)

    def test_finite_obstruction(self):
        from review_line_positions import bodies
        terms = bodies({"blo_limit", "blo_escape"}, theorems=True)
        for statement in terms.values():
            self.assertIn("¬ SameRow Q i o", statement)
        self.assertIn("am_mul Q e o m g d → am_mul Q e o m t l → IntrinsicSum Q t l k → Within Q e o d k",
                      " ".join(terms["blo_limit"].split()))
        self.assertIn("Within Q e o n c → ¬ BLoLine", " ".join(terms["blo_escape"].split()))

    def test_result_conjunctions(self):
        from review_line_positions import bodies
        names = {n[len(NS):] for n, row in self.data.items() if n.startswith(NS)
                 and row[1] == "definition" and NS + "BUBSD" in row[3]}
        self.assertEqual(len(names), 13)
        for name, statement in bodies(names).items():
            with self.subTest(declaration=name):
                self.assertEqual(len(re.findall(r"\bBUBSD\b", statement)), 1)
                self.assertIn("BUBSD Q e o ↔ ∀ A B", statement)

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))


class FiniteReadings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = run_path(str(audit.HERE / "readings.py"))

    def test_counts_and_positions(self):
        e = self.examples
        tangent = e["sample"](11, 35, e["TANGENT"])
        secant = e["sample"](11, 35, e["SECANT"])
        self.assertEqual(tangent["losses"], [47, 47, 90])
        self.assertEqual(secant["losses"], [47, 10, 35])
        for result in (tangent, secant):
            self.assertTrue(result["exact"] and result["balance"] and all(result["passes"]))
            self.assertEqual(result["errors"], [6, 6, 6])
        early = e["sample"](11, 34, e["SECANT"])
        self.assertEqual(early["remaining"], secant["remaining"])
        self.assertTrue(early["balance"])
        self.assertFalse(any(early["passes"]))

    def test_signed_success_does_not_supply_multiplicity(self):
        e = self.examples
        wrong = e["sample"](11, 35, e["WRONG_REPEAT"])
        self.assertEqual(wrong["losses"], [47, 47, 10])
        self.assertTrue(all(wrong["passes"]))
        self.assertFalse(wrong["exact"] or wrong["balance"])

    def test_small_prime_false_positive(self):
        e = self.examples
        miss = e["sample"](7, 54, e["MISSES"])
        self.assertTrue(miss["balance"] and all(miss["passes"]))
        self.assertEqual(miss["losses"], [0, 0, 0])
        self.assertFalse(miss["exact"])

    def test_later_depths(self):
        cases, passed = self.examples["verify"]()
        self.assertGreater(cases, passed)
        self.assertGreater(passed, 0)


if __name__ == "__main__":
    unittest.main()
