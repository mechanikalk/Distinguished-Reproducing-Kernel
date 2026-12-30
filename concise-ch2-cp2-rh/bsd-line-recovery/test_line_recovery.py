"""Check the line witnesses, dependency boundaries and original BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_line_recovery as audit
from check_line_recovery import BRANCH, NS, points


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
                          if not name.startswith("bsd-line-recovery/")}, audit.summary()["sources"])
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
        for n in ("bdr_total", "BUFree", "BDrLines", "BUIndependent", "BOFades"):
            self.assertIn(NS+n, deps)
        for n in ("BUBSD", "BLoResult", "BSgBuild", "BPoAt", "BSpSlice", "biv_exact"):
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
        self.data[audit.ENTRY][3].remove(NS+"blo_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"blo_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"blo_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_line_recovery import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        earlier = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), earlier.keys())
        for pair, prior in earlier.items():
            self.assertEqual(now[pair] - {"BDrRead"}, prior)
        self.assertIn("BDrRead", now[("BUIndependent", "BOFades")])
        self.assertIn("bzk_rank", earlier[("BUIndependent", "BOFades")])

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-line-recovery/", report)

    def test_recovery_before_prime_tests(self):
        for n in ("CountPrime", "CountDvd", "BUCount", "BUMask", "BOTotal", "BOFades",
                  "BUCoeff", "BOThin", "BUBSD"):
            self.assertIn(NS + n, self.data)
            for proof in ("bdr_four", "bdr_free", "bdr_chain", "bdr_drop", "bdr_rigid"):
                with self.subTest(proof=proof, supplier=n):
                    self.assertNotIn(NS+n, points.lock.closure(self.data, NS+proof))

    def test_only_abscissas(self):
        from review_line_recovery import bodies
        terms = bodies({"BDrLines", "BDrBetween"})
        lines = " ".join(terms["BDrLines"].split())
        self.assertEqual(lines.count("BULine Q e o A B"), 4)
        for tail in ("x u a", "x u b", "x v c", "x v d"):
            self.assertIn("BULine Q e o A B " + tail, lines)
        for pair in ("x u", "x v", "u v", "a b", "c d"):
            self.assertIn("¬ SameRow Q " + pair, lines)
        for pos in "xuvabcd":
            self.assertIn(f"(H {pos} ∧ ¬ C {pos})", terms["BDrBetween"])
        for extra in ("Whole", "BUPoint", "BUFree", "BORepeat", "BUCount", "BUMask"):
            self.assertNotIn(extra, lines)

    def test_relative_steps(self):
        from review_line_recovery import bodies
        terms = bodies({"bdr_drop", "bdr_free", "bdr_chain"}, theorems=True)
        self.assertIn("¬ BUSpan Q e o A B C u x", terms["bdr_drop"])
        self.assertIn("BUFree Q e o A B C k ∧", terms["bdr_free"])
        self.assertIn("¬ BUSpan Q e o A B C k y", terms["bdr_free"])
        self.assertIn("BDrBetween Q e o A B H C ∧ BDrBetween Q e o A B T H", terms["bdr_chain"])
        self.assertIn("¬ SameRow Q i o", terms["bdr_chain"])
        for statement in terms.values():
            self.assertNotIn("BUMask", statement)
            self.assertNotIn("CountPrime", statement)

    def test_comparison_has_no_order_premise(self):
        from review_line_recovery import bodies
        terms = bodies({"bdr_rigid", "bdr_read", "bdr_inside"}, theorems=True)
        self.assertNotIn("Whole", terms["bdr_rigid"])
        for name in ("bdr_read", "bdr_inside"):
            result = " ".join(terms[name].split())
            self.assertIn("Whole Q e o E ∧ Whole Q e o J ∧ (∃ g, BUMask Q e o E J g)", result)
            self.assertIn("∀ g, BUMask Q e o E J g → BDrRead Q e o A B h E J g", result)
            self.assertNotIn("BOFades", result)
        same = " ".join(bodies({"BDrRead"})["BDrRead"].split())
        self.assertIn("BOTotal Q e o G n t ∧ BOTotal Q e o I n t", same)
        self.assertIn("BOTotal Q e o G n x ↔ BOTotal Q e o I n x", same)
        self.assertIn("BUIndependent Q e o A B i ↔ BUIndependent Q e o E J j", same)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o (BUCoeff Q e o E J g) j", same)

    def test_result_conjunctions(self):
        from review_line_recovery import bodies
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

    def test_one_pair_leaves_a_competitor(self):
        e = self.examples
        left = e["outputs"](e["CURVE"], e["P"], e["U"])
        self.assertEqual(left, (-2, 46))
        self.assertEqual(e["outputs"](e["OTHER"], e["SWAP_P"], e["SWAP_U"]), left)
        self.assertNotEqual(e["CURVE"], e["OTHER"])
        for depth in range(4):
            def total(curve):
                return e["rows"]["totals"](e["rows"]["layers"](*curve)[depth])
            first, second = total(e["CURVE"]), total(e["OTHER"])
            self.assertEqual(first[2], 2 + depth)
            self.assertEqual(second[2], first[2])
            self.assertNotEqual(first[11], second[11])

    def test_signs_and_repeated_input(self):
        e = self.examples
        x, u, v = (e[n][0] for n in ("P", "U", "V"))
        a = e["outputs"](e["CURVE"], e["P"], e["U"])
        b = e["outputs"](e["CURVE"], e["P"], e["V"])
        self.assertIn(x, b)
        for left in (a, a[::-1]):
            for right in (b, b[::-1]):
                self.assertEqual(e["recover"](x, u, v, left, right), e["CURVE"])
        with self.assertRaisesRegex(ValueError, "distinct rows"):
            e["recover"](x, u, v, (a[0], a[0]), b)
        with self.assertRaisesRegex(ValueError, "different sums"):
            e["recover"](x, u, u, a, a)


if __name__ == "__main__":
    unittest.main()
