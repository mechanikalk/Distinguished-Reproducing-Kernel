"""Check bounded cell recovery, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_cell_return as audit
from check_cell_return import BRANCH, NS, points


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

    def test_same_cubic_difference(self):
        left = points.lock.closure(self.data, NS + "BUIndependent")
        right = points.lock.closure(self.data, NS + "BUCoeff") | points.lock.closure(self.data, NS + "BOFades")
        self.assertEqual({n for n in left & right if n.startswith(NS)}, {NS + "BUError"})
        for name in ("bce_fit", "bce_first", "bce_rank"):
            scope = points.lock.closure(self.data, NS + name)
            self.assertTrue({NS + item for item in ("BUError", "BUPoint", "BUHit", "BUCoeff", "BOTotal")} <= scope)

    def test_what_the_marks_presuppose(self):
        for name in ("BCeIn", "BCeGate", "BCeList", "BCePositive", "BCeTotal", "BCeFit", "BCeTrial"):
            scope = points.lock.closure(self.data, NS + name)
            self.assertEqual(NS + "BUFree" in scope, name == "BCeTrial")
            self.assertEqual(NS + "BUPoint" in scope, name == "BCeTrial")
            self.assertNotIn(NS + "BUIndependent", scope)
        scope = points.lock.closure(self.data, NS + "bce_freedom")
        self.assertIn(NS + "BUFree", scope)
        self.assertNotIn(NS + "BGdJump", scope)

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
        self.data[NS+"bce_result"][3].remove(NS+"bul_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bul_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bul_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BCe" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_same_equation_and_layer(self):
        s = self.statement("Return", "def BCeResult ")
        self.assertIn("∀ i j G, BORepeat Q e o (BUCoeff Q e o A B h) j G → (BUIndependent Q e o A B i ↔", s)
        self.assertIn("BVPick Q e o A B i C F ↔ BCeFit Q e o A B p j i F (BOTotal Q e o G)", s)
        self.assertNotIn("BOFades", s)
        self.assertNotIn("BOThin", s)

    def test_point_free_marks(self):
        s = self.statement("Gate", "def BCeGate ")
        self.assertTrue(s.endswith("BCeIn Q e o r x y ∧ BPoAt Q e o n n x"))
        self.assertNotIn("BUPoint", self.statement("Marks", "def BCeList "))
        self.assertNotIn("BUPoint", self.statement("Balance", "def BCeFit "))

    def test_trial_needs_free(self):
        s = self.statement("Trial", "def BCeTrial ")
        self.assertIn("BUFree Q e o A B H x", s)
        self.assertNotIn("BUPoint", s)
        self.assertTrue(self.statement("Freedom", "theorem bce_freedom ").endswith("¬ ¬ BUIndependent Q e o A B i"))

    def test_one_count_for_every_prime_and_depth(self):
        s = self.statement("Common", "def BCeTotal ")
        self.assertIn("rc_count Q e o l ∧ ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →", s)
        self.assertIn("BCeWide Q e o r p → BCeTally Q e o A B p (BCeGate Q e o n r) l ∧ "
                      "∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →", s)
        self.assertIn("∀ k, BCeFit Q e o A B p i k (BCeGate Q e o n r) (BOTotal Q e o G) ↔ SameRow Q k l", s)

    def test_fix_trial_before_prime(self):
        s = self.statement("Rank", "theorem bce_uniform ")
        self.assertIn("(∀ x y, F x y → BCeIn Q e o r x y) ∧ ∀ p, CountPrime Q e o p →", s)
        self.assertTrue(s.endswith("∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G → "
                                   "BCeFit Q e o A B p j i F (BOTotal Q e o G)"))

    def test_first_and_growth(self):
        s = self.statement("First", "theorem bce_first ")
        self.assertIn("BUIndependent Q e o A B e ↔ BCePositive Q e o A B h n i G", s)
        s = self.statement("First", "theorem bce_many ")
        self.assertIn("(ind : BUIndependent Q e o A B e) (hk : rc_count Q e o k)", s)
        self.assertIn("∀ s l, rc_count Q e o s → Within Q e o r s → "
                      "BCeTotal Q e o A B h n s l → Within Q e o k l", s)


if __name__ == "__main__":
    unittest.main()
