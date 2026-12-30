"""Check effect of the signed prefix estimates and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_prefix_energy as audit
from check_prefix_energy import BRANCH, NS, points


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
        self.data[NS+"ben_result"][3].remove(NS+"brc_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"brc_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"brc_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_prefix_energy import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.supplier.supplier.supplier.supplier.supplier.supplier.HERE / "CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows} | {"bzk_rank", "bhw_peaks", "bhw_high"}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_exact_match_uses_only_the_table_and_cells(self):
        from review_prefix_energy import bodies
        terms = bodies({"BEnMatch", "BCuCorners", "BUReading"})
        match = " ".join(terms["BEnMatch"].split())
        self.assertIn("T q t ∧ IntrinsicSum Q q k t ∧ rpow_at Q e o q k l", match)
        self.assertIn("CountRead Q e o (BVLeft Q e o A B p R) m c r", match)
        self.assertIn("BGdJump Q e o T p x", match)
        self.assertIn("IntrinsicSum Q c l N ∧ IntrinsicSum Q N x y", match)
        self.assertIn("BUFree Q e o A B H x", terms["BCuCorners"])
        self.assertIn("BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H) ↔ SameRow Q s t",
                      terms["BUReading"])

    def test_same_candidate(self):
        from review_prefix_energy import bodies
        terms = bodies({"ben_chain", "ben_nodes", "ben_eight", "ben_corners"}, theorems=True)
        nodes = " ".join(terms["ben_nodes"].split())
        self.assertLess(nodes.index("BCuCorners"), nodes.index("BVOutside"))
        self.assertLess(nodes.index("BVOutside"), nodes.index("∀ i G"))
        self.assertIn("BEnMatch Q e o A B q R (BOTotal Q e o G) p ↔ SameRow Q i j", nodes)
        self.assertIn("BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H)", nodes)
        self.assertIn("BUChain Q e o A B i C ↔ ∃ j F R, BCuCorners Q e o A B j C F R", terms["ben_chain"])
        self.assertIn("∀ x y, S x y ↔ R x y", terms["ben_corners"])
        self.assertIn("BEnCompare Q e o o c q e C R", terms["ben_eight"])

    def test_strict_span_comparison(self):
        from review_prefix_energy import bodies
        s = " ".join(bodies({"BEnCompare"})["BEnCompare"].split())
        for item in ("BUChain Q e o A B j H", "(∀ u, H u → C u) ∧ C x ∧ ¬ H x", "∀ a c, U a c → H a",
                     "∀ k V, ¬ BCuCorners Q e o A B k C V U",
                     "∀ t, BVMarked Q e o p R t → ¬ BVMarked Q e o p U t",
                     "∀ N, BVTally Q e o A B p R N ↔ BVTally Q e o A B p U N",
                     "∀ T, BEnMatch Q e o A B q R T p ↔ BEnMatch Q e o A B q U T p"):
            self.assertIn(item, s)
        self.assertLess(s.index("∃ H U x b"), s.index("BVOutside"))

    def test_same_prefixes_distinct_scales(self):
        from review_prefix_energy import bodies
        terms = bodies({"BEnRead", "BEnRelative", "BEnSmall", "BEnAdjacent", "BEnAtDepth"})
        self.assertIn("BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)", terms["BEnRead"])
        self.assertIn("BEnSquare Q e o (BSpSlice Q e o G l)", terms["BEnRead"])
        for key, products in [("BEnRelative", "n v c → am_mul Q e o c v z"),
                              ("BEnAdjacent", "l n y → am_mul Q e o y v z"),
                              ("BEnSmall", "l n y → am_mul Q e o l y z")]:
            self.assertIn("BEnRead Q e o G n l v h g", terms[key])
            self.assertIn("am_mul Q e o " + products, terms[key])
        depth = " ".join(terms["BEnAtDepth"].split())
        self.assertIn("BOFades Q e o F j → BEnRelative Q e o G", depth)
        self.assertIn("BOFades Q e o F i → BOFades Q e o F j → BEnAdjacent Q e o G", depth)
        self.assertIn("BEnSmall Q e o G → BOFades Q e o F i ∧ BOFades Q e o F j", depth)

    def test_result_conjunctions(self):
        from review_prefix_energy import bodies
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
    def test_prefixes(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(module["check"](), 80250)
        module["examples"]()

    def test_cubes(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertGreaterEqual(module["cube_check"](), 3)


if __name__ == "__main__":
    unittest.main()
