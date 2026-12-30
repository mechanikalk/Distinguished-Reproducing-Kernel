"""Check effect of prime frequency bounds and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_prime_frequency as audit
from check_prime_frequency import BRANCH, NS, points


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.kinds = points.declarations(points.files(pkg=BRANCH), BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_full(self):
        self.assertTrue(audit.ROUTES)
        self.assertTrue(audit.STATEMENTS)
        self.assertTrue(audit.INDEPENDENT)
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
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
        self.data[NS+"bpf_result"][3].remove(NS+"ben_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"ben_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"ben_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_prime_frequency import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.supplier.supplier.supplier.supplier.supplier.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows} | {"bzk_rank", "bhw_peaks", "bhw_high", "bpf_independent"}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_same_table_both_depths(self):
        from review_prime_frequency import bodies
        terms = bodies({"bpf_depth", "bpf_chain", "bpf_independent"}, theorems=True)
        for name, term in terms.items():
            term = " ".join(term.split())
            self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G", term)
            self.assertIn("BCuCorners Q e o A B j C F R", term)
            self.assertIn("BOThin Q e o (BPfFew Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) r)", term)
            self.assertNotIn("BOThin Q e o G", term)
            self.assertNotIn("BOFades", term)
        self.assertIn("↔ SameRow Q i j", terms["bpf_depth"])
        self.assertIn("BUChain Q e o A B i C ↔ ∃ j F R", terms["bpf_chain"])
        self.assertIn("BUIndependent Q e o A B i ↔ ∃ C j F R", terms["bpf_independent"])

    def test_few_checks_every_subcollection(self):
        from review_prime_frequency import bodies
        s = " ".join(bodies({"BPfFew"})["BPfFew"].split())
        self.assertIn("SameRow Q y o ∨ (SameRow Q y e ∧ ∀ t x", s)
        self.assertIn("BPgPrime Q e o t p → CountDvd Q e o p a → C p", s)
        self.assertIn("BODiv Q e o (BPgUnit Q e o t) a x → Within Q e o x r", s)
        self.assertNotIn("∃ t", s)

    def test_same_rate_and_mask(self):
        from review_prime_frequency import bodies
        terms = bodies({"BPfResult", "BPfRate"})
        res = " ".join(terms["BPfResult"].split())
        self.assertIn("BPfRate Q e o h G k ∧ BPfRate Q e o h (BSmSize Q e o G) k ∧ "
                      "¬ BOThin Q e o (BSmSize Q e o G)", res)
        s = " ".join(terms["BPfRate"].split())
        self.assertIn("BOScan Q e o (BODiv Q e o (BPgUnit Q e o h)) o n s", s)
        self.assertIn("am_mul Q e o n n b → am_mul Q e o n b l → am_mul Q e o k l v", s)
        self.assertIn("∀ j z, rc_count Q e o j → Within Q e o j n → am_mul Q e o j v z", s)
        self.assertIn("BSmSize Q e o (BOScan Q e o G o)", s)
        self.assertIn("BOTotal Q e o G j a → am_mul Q e o s a r → Box Q e o r z", s)

    def test_moment(self):
        from review_prime_frequency import bodies
        term = " ".join(bodies({"bpf_moment"}, theorems=True)["bpf_moment"].split())
        self.assertEqual(term.count("BODiv Q e o (BPgUnit Q e o t)"), 3)
        self.assertIn("IntrinsicSum Q n s l", term)
        self.assertIn("am_mul Q e o l s b", term)
        self.assertIn("am_mul Q e o s n x", term)
        self.assertIn("IntrinsicSum Q b x y", term)
        self.assertIn("am_mul Q e o n q z) : Within Q e o z y", term)

    def test_result_conjunctions(self):
        from review_prime_frequency import bodies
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
    def test_bounds(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(module["check"](), 60060)

    def test_all_subcollections(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(module["selections"](), 17509)

    def test_coverage(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(module["coverage"](), 166)
        hits, x, s, q = module["counts"](6)
        self.assertEqual((s[1000], q[1000]), (1293, 1977))
        self.assertEqual([x[n] for n in (1, 5, 25, 35, 175)], [0, 1, 1, 2, 2])
        self.assertEqual(hits[35], (5, 7))


if __name__ == "__main__":
    unittest.main()
