"""Check effect of repeated prime intersections and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_prime_multiplicity as audit
from check_prime_multiplicity import BRANCH, NS, points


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
        self.data[NS+"brc_result"][3].remove(NS+"bhw_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bhw_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bhw_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_prime_multiplicity import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.supplier.supplier.supplier.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows} | {"bzk_rank", "bhw_peaks", "bhw_high"}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_existing_restrictions(self):
        from review_prime_multiplicity import bodies
        prior = bodies({"BUReading", "BPySteps", "BCuCorners", "BRcJoint", "BUStep"})
        self.assertIn("BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H) ↔ SameRow Q s t",
                      prior["BUReading"])
        self.assertIn("BUFree Q e o A B H x", prior["BCuCorners"])
        self.assertIn("BSgMeet Q e o A B n t I (BODiv Q e o H) x y", prior["BPySteps"])
        self.assertIn("BCuCorners Q e o A B i C F R", prior["BRcJoint"])
        self.assertIn("BOThin Q e o (BUCoeff Q e o A B h) ∧", prior["BUStep"])
        self.assertIn("BOThin Q e o (BODiv Q e o G) ↔ BUAdvance Q e o A B s", prior["BUStep"])

    def test_repeated_factors(self):
        from review_prime_multiplicity import bodies
        terms = bodies({"BRcProduct", "BRcJoint", "BRcPick", "BRcSome", "BRcWindow", "BRcResult"})
        self.assertIn("¬ CountDvd Q e o p t → am_mul Q e o p d v → R k v", terms["BRcProduct"])
        self.assertNotIn("CountDvd Q e o p d", terms["BRcProduct"])
        self.assertIn("am_mul Q e o u u x → am_mul Q e o x b y", terms["BRcWindow"])
        self.assertIn("BRcWindow Q e o b u n ∨ Within Q e o b j", terms["BRcPick"])
        self.assertIn("¬ CountDvd Q e o u v", terms["BRcPick"])
        self.assertIn("¬ SameRow Q j o ∧ Within Q e o u n", terms["BRcPick"])
        self.assertIn("BRcPick Q e o A B h i t b k n", terms["BRcSome"])
        for part in ("BPySteps Q e o A B h p i C F G", "BCuTrace Q e o A B l R p a ∧ BUCoeff",
                     "BKAt Q e o H n p y ∧ BKAt Q e o J n m z", "IntrinsicSum Q x d c"):
            self.assertIn(part, terms["BRcJoint"])
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BRcSome", terms["BRcResult"])

    def test_fixed_product(self):
        from review_prime_multiplicity import bodies
        terms = bodies({"brc_fixed", "brc_corners", "brc_single"}, theorems=True)
        fixed = " ".join(terms["brc_fixed"].split())
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o "
                      "(BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i", fixed)
        self.assertIn("BUChain Q e o A B i C ↔", terms["brc_corners"])
        self.assertIn("rpow_at Q e o p j u → am_mul Q e o d m v → Within Q e o v j", terms["brc_single"])
        self.assertNotIn("BOFades", terms["brc_single"])
        self.assertNotIn("BOThin", terms["brc_single"])

    def test_result_conjunctions(self):
        from review_prime_multiplicity import bodies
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
    def test_intersections(self):
        module = run_path(str(audit.HERE / "readings.py"))
        for case in module["CASES"]:
            module["check"](*case)

    def test_windows(self):
        self.assertEqual(run_path(str(audit.HERE / "readings.py"))["descent"](), 360370)


if __name__ == "__main__":
    unittest.main()
