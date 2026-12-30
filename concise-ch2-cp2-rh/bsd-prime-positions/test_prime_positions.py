"""Check prime positions, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest

import check_prime_positions as audit
from check_prime_positions import BRANCH, NS, points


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

    def test_no_auxiliary_coefficient_filter(self):
        # Use the two mathematical results, before packaging the predecessor.
        for name in ("bqt_pair", "bqt_accuracy"):
            scope = points.lock.closure(self.data, NS + name)
            for excluded in ("BFsKeep", "BMvMeet", "BIcProduct", "BJtMeet",
                             "BJtEstimate", "BJtResult", "BOFades", "BUClaim", "BUBSD"):
                with self.subTest(name=name, excluded=excluded):
                    self.assertNotIn(NS + excluded, scope)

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
        self.data[NS+"bqt_result"][3].remove(NS+"bjt_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bjt_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bjt_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BQt" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_same_equation_and_insertion(self):
        s = self.statement("Return", "def BQtResult ")
        self.assertIn("∀ i H, BORepeat Q e o (BUCoeff Q e o A B h) i H → BQtAccuracy Q e o H", s)
        self.assertIn("∀ C F x y, BVPick Q e o A B i C F → BUPoint Q e o A B x y → "
                      "BUFree Q e o A B C x → BQtPair Q e o A B h q i j C F x y", s)
        self.assertIn("BUIndependent Q e o A B j → ∃ C F x y", s)
        self.assertIn("BUFree Q e o A B C x ∧ BQtPair Q e o A B h q i j C F x y", s)
        self.assertNotIn("BOFades", s)

    def test_fixed_cubes(self):
        s = self.statement("Pair", "def BQtPair ")
        self.assertLess(s.index("∃ R S l k z"), s.index("∀ G, BORepeat"))
        self.assertIn("BCuDouble Q e o A B x z y R S", s)
        self.assertIn("BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S", s)
        self.assertEqual(s.count("BQtFace Q e o A B h j l k x C F G R S"), 2)
        self.assertIn("BQtRoom Q e o A B h C F (BODiv Q e o G) S x y", s)
        self.assertIn("BQtAccuracy Q e o (BODiv Q e o G)", s)

    def test_all_removed_cells(self):
        s = self.statement("Face", "def BQtFace ")
        self.assertIn("CountRead Q e o (BQtSide Q e o A B p R S) m a b ∧ SameRow Q a l", s)
        self.assertIn("IntrinsicSum Q d l c ∧ IntrinsicSum Q s b r", s)
        self.assertIn("∀ t a b, BQtSide Q e o A B p R S t → S a b → BVCell Q e o p a b t", s)
        self.assertIn("BUFree Q e o A B C a ∧ BVFresh Q F a", s)
        self.assertIn("BUSpan Q e o A B C a u ↔ BUSpan Q e o A B C x u", s)
        self.assertIn("BPyStep Q e o A B p F G a b", s)

    def test_same_descent_and_all_divisors(self):
        s = self.statement("Room", "def BQtRoom ")
        self.assertLess(s.index("∃ b,"), s.index("∀ l t,"))
        self.assertLess(s.index("∀ l t,"), s.index("∃ s u v z,"))
        self.assertLess(s.index("∃ s u v z,"), s.index("∀ c p,"))
        self.assertIn("BSimRange Q e o A B h (BVInsert Q F x y) H b l t s u v z", s)
        self.assertIn("CountPrime Q e o p → BVAt Q e o p z c → U p ∧ ∃ a n d,", s)
        self.assertIn("∀ r g, S r g → BVFresh Q F r → BPtMark", s)
        self.assertEqual(s.count("H u v z c p a n d d"), 2)

    def test_observation(self):
        s = self.statement("Mix", "def BQtMix ")
        self.assertIn("IntrinsicSum Q a e i ∧ IntrinsicSum Q s i p ∧ IntrinsicSum Q b e t", s)
        self.assertIn("BKAt Q e o H n p u ∧ BKAt Q e o H m q v", s)
        self.assertIn("am_mul Q e o t p g ∧ am_mul Q e o s q h ∧ IntrinsicSum Q g h k", s)
        self.assertIn("am_mul Q e o s t d ∧ am_mul Q e o t u l ∧ am_mul Q e o s v r ∧ IntrinsicSum Q l r z", s)
        self.assertNotIn("BOTotal", s)

    def test_uniform_error(self):
        s = self.statement("Accuracy", "def BQtAccuracy ")
        self.assertIn("∃ f, rc_count Q e o f ∧ ∀ c j p q a b n m", s)
        self.assertIn("IntrinsicSum Q c e j", s)
        self.assertIn("CountDivision Q e o p n c a → CountDivision Q e o q m j b", s)
        self.assertIn("∃ k d z, BQtMix Q e o H p q a b n m k d z", s)
        self.assertIn("∀ k d z, BQtMix Q e o H p q a b n m k d z", s)
        self.assertIn("Within Q e o d k ∧ ∀ x r, BOTotal Q e o H c x → H j r", s)
        self.assertIn("am_mul Q e o k x y ∧ am_mul Q e o d r h ∧ IntrinsicSum Q y h z ∧ BEBox Q e o i k c h", s)
        self.assertIn("BEBox Q e o i e c x → BEBox Q e o l k c z", s)
        self.assertIn("BEBox Q e o i k c z → BEBox Q e o l e c x", s)


if __name__ == "__main__":
    unittest.main(verbosity=2)
