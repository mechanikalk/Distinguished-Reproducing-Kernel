"""Check fixed cutoffs, signs, shared witnesses and proof dependencies."""
import gzip
import json
import unittest
from math import gcd

import readings

import check_square_mass as audit
from check_square_mass import BRANCH, NS, points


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
                          if not name.startswith("bsd-square-mass/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byq_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byp_rank", "BYpSpan", "BYpQuiet", "byq_joint", "BOThin",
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
        self.data[audit.ENTRY][3].remove(NS+"byp_core")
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
        from review_square_mass import same_row_mentions, target_references, measurements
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

    def test_auxiliary_choices_disappear(self):
        from review_square_mass import measurements
        statement = measurements(self.data, audit.CORE_ENTRY)
        for name in ("BUCoeff", "BUMask", "BYqTail", "BYqBoth", "BClLoss", "BOTotal"):
            self.assertIn(name, statement)
        proof = points.lock.closure(self.data, audit.CORE_ENTRY)
        for name in ("BYqImage", "BYqPart", "BYqMass"):
            self.assertIn(NS+name, proof)
            self.assertNotIn(name, statement)
        for name in ("BOFades", "BOThin", "BUBSD", "BUIndependent"):
            self.assertNotIn(NS+name, proof)

    def test_quantifiers(self):
        from review_square_mass import bodies
        terms = {name: " ".join(body.split()) for name, body in
                 bodies({"BYqJoint", "BYqBoth", "BYqTail", "BYqPay", "BYqCore"}).items()}
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) o → BYqPay", terms["BYqJoint"])
        self.assertNotIn("BOFades", terms["BYqCore"])
        self.assertIn("↔ BYqBoth", terms["BYqCore"])
        self.assertIn("∀ n a x c, rc_count Q e o n → Within Q e o b n →", terms["BYqBoth"])
        self.assertIn("∀ n y, rc_count Q e o n → Within Q e o d n → BOTotal", terms["BYqTail"])
        self.assertLess(terms["BYqPay"].index("∃ k,"), terms["BYqPay"].index("∀ m,"))
        self.assertLess(terms["BYqPay"].index("∀ m,"), terms["BYqPay"].index("∃ b,"))

    def test_advancement_conditions(self):
        from review_square_mass import advancement, measurements
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        self.assertEqual({name for name, _, _ in advancement(scopes)},
                         {"bcn_sample", "bcn_marks", "bop_slice", "bsp_span"})

    def test_signed_hypothesis(self):
        args = self.args[NS+"byq_pay"]
        self.assertEqual([b[2] for b in args[-2:]], [NS+"BYqTail", NS+"BOThin"])
        self.assertIn(NS+"BYqPay", next(r[2] for r in self.kernel[1] if r[0] == NS+"byq_pay"))


class Finite(unittest.TestCase):
    def test_repeated_factors_and_unit(self):
        self.assertEqual(readings.source(5**4, 5), 1)
        for n in (7**3, 7**4, (7**3)*(5**2)):
            self.assertEqual(readings.source(n, 5), 49)
        self.assertEqual(sorted(readings.blocks(7, 5, 1000)), [7, 35, 49, 175, 245, 875])
        self.assertEqual(sorted(readings.blocks(49, 5, 2500)), [343, 1715, 2401])

    def test_disjoint_support(self):
        seen = {}
        for m in range(1, 1001):
            if gcd(m, 5) != 1:
                continue
            for n in readings.blocks(m, 5, 1000):
                self.assertNotIn(n, seen)
                self.assertEqual(readings.source(n, 5), m)
                seen[n] = m
        self.assertEqual(set(seen), set(range(1, 1001)))

    def test_equal_counts_different_positions(self):
        self.assertEqual(readings.first_marks(), [(35, 10, 634), (10, 10, 659)])

    def test_both_signs(self):
        self.assertEqual(readings.check(0, 8, 1, 5), (1041, 24, 7, -7336, 1378328, 1370992))
        self.assertEqual(readings.check(-1, 1, 35, 11), (1012, 14, 13, -91838, 1535562, 1443724))


if __name__ == "__main__":
    unittest.main()
