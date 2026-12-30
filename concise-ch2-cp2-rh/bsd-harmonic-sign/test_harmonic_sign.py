"""Check trial positions and signed totals, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_harmonic_sign as audit
from check_harmonic_sign import BRANCH, NS, points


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

    def test_only_common_cubic_difference(self):
        left = points.lock.closure(self.data, NS + "BUIndependent")
        right = points.lock.closure(self.data, NS + "BUCoeff") | points.lock.closure(self.data, NS + "BOFades")
        self.assertEqual({n for n in left & right if n.startswith(NS)}, {NS + "BUError"})

    def test_restrictive_conjunctions(self):
        trial = points.lock.closure(self.data, NS + "BCeTrial")
        self.assertIn(NS + "BUFree", trial)
        self.assertNotIn(NS + "BUIndependent", trial)
        for name in ("bhs_detect", "bhs_rank", "bhs_fit"):
            scope = points.lock.closure(self.data, NS + name)
            self.assertIn(NS + "BUFree", scope)
            self.assertIn(NS + "bhs_whole", scope)
            self.assertNotIn(NS + "BOFades", scope)
        self.assertNotIn(NS + "BUIndependent", points.lock.closure(self.data, NS + "bhs_detect"))
        self.assertNotIn(NS + "BUFree", points.lock.closure(self.data, NS + "BCeFit"))
        self.assertIn(NS + "BGdJump", points.lock.closure(self.data, NS + "bhs_fit"))
        self.assertIn(NS + "bhs_band", points.lock.closure(self.data, audit.ENTRY))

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
        self.data[NS+"bhs_result"][3].remove(NS+"bce_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bce_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bce_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BHs" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_signed_band(self):
        s = self.statement("Band", "def BHsBand ")
        self.assertIn("∀ i j G, BORepeat Q e o F i G", s)
        self.assertIn("IntrinsicSum Q i j k → BHsPrefix Q e o G j m N", s)
        s = self.statement("Prefix", "def BHsPrefix ")
        self.assertIn("BOTotal Q e o G n x → BEBox Q e o k v n x", s)
        self.assertIn("BHsArea Q e o G k v n ∧ BHsAverage Q e o G k v n", s)

    def test_actual_rows(self):
        s = self.statement("Layer", "theorem bhs_layer ")
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G", s)
        self.assertIn("IntrinsicSum Q i e j", s)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j", s)
        self.assertIn("BHsRelative Q e o G ∧ BHsRelative Q e o (BSpRough Q e o t G)", s)
        for dep in ("BOThin", "BUIndependent", "BMagCover"):
            self.assertNotIn(dep, s)

    def test_same_clearing(self):
        s = self.statement("Relative", "def BHsRelative ")
        self.assertIn("∃ B, rc_count Q e o B ∧ ∀ n l z a y", s)
        self.assertIn("BOTotal Q e o (BSpSlice Q e o G l) n z", s)
        self.assertIn("BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) n a", s)
        self.assertTrue(s.endswith("am_mul Q e o k z y → Box Q e o y a"))

    def test_preserve_positions(self):
        s = self.statement("Span", "theorem bhs_forced_depth ")
        self.assertIn("(∃ b, F a b) ↔ ∃ b, G a b", s)
        self.assertIn("SameRow Q i j ∧ ∀ z, C z ↔ H' z", s)
        s = self.statement("Fit", "theorem bhs_fit ")
        self.assertIn("¬ C z ↔ ∃ U r, BCeTrial Q e o A B i C U", s)
        self.assertIn("(∃ b, F a b) ↔ ∃ b, U a b", s)
        self.assertLess(s.index("∃ U r"), s.index("∀ p, CountPrime"))
        self.assertLess(s.index("∀ p, CountPrime"), s.index("∀ j G, BORepeat"))
        self.assertIn("BCeFit Q e o A B p j i U (BOTotal Q e o G)", s)

    def test_no_assumed_axis_or_rank(self):
        s = self.statement("Return", "def BHsResult ")
        self.assertIn("∃ z, ¬ Aligned Q e z", s)
        self.assertIn("BUIndependent Q e o A B i ↔ ∃ C F, BCeTrial", s)
        self.assertEqual(s.count("BOFades Q e o (BUCoeff Q e o A B h)"), 2)
        self.assertNotIn("BUBSD", s)
        self.assertNotIn("BUClaim", s)


if __name__ == "__main__":
    unittest.main()
