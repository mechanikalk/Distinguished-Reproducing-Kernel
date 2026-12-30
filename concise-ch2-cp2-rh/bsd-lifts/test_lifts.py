"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_lifts as audit
from check_lifts import BRANCH, NS, points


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
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def source(self, module):
        return " ".join((audit.HERE / ("BLf" + module + ".lean")).read_text().split())

    def statement(self):
        return self.source("Return").split("theorem blf_result")[0]

    def test_old_before_any_extension(self):
        stmt = self.statement().split("∀ C F, BVPick")[1]
        self.assertIn("Q e o A B i C F → ¬ SameRow Q i o → "
                      "(∃ a, rc_count Q e o a ∧ ∀ b l t,", stmt)
        self.assertIn("∃ s x y z, rc_count Q e o s ∧ C x ∧ ¬ BUFree Q e o A B C x ∧ "
                      "BSimRange Q e o A B h F G b l t s x y z", stmt)
        self.assertLess(stmt.index("BSimRange"), stmt.index("∀ u, BULive"))
        self.assertIn("∀ u, BULive Q e o A B u → BUFree Q e o A B C u → ∃ x₁ y₁ z₁,", stmt)
        self.assertIn("BUSpan Q e o A B C u x₁ ∧ BUFree Q e o A B C x₁ ∧ "
                      "¬ BUSpan Q e o A B C x₁ u", stmt)

    def test_both_signs_and_all_prefixes(self):
        stmt = self.statement()
        self.assertIn("∀ C x y z u s, BUClosed Q e o A B C → C x → BUPoint Q e o A B x y", stmt)
        self.assertEqual(stmt.count("(∀ p, CountPrime Q e o p → Within Q e o p s → (∀ i,"), 2)
        self.assertEqual(stmt.count("∀ F m a b,"), 2)
        for y in "yz":
            self.assertEqual(stmt.count(f"(BVCell Q e o p x {y} i ↔ BVCell Q e o p x₁ {y}₁ i)"), 2)
            self.assertEqual(stmt.count(
                f"(CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x {y})) m a b ↔ "
                f"CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ {y}₁)) m a b)"), 2)

    def test_fixed_finite_list_misses_both(self):
        stmt = self.statement()
        self.assertIn("∀ r H, BVList Q e o A B r H → (∀ a b, H a b → ¬ C a) → "
                      "∀ d, rc_count Q e o d → ∃ p m i j, CountPrime Q e o p ∧ "
                      "¬ Within Q e o p d ∧ ¬ CountDvd Q e o p h", stmt)
        for y, i in (("y", "i"), ("z", "j")):
            self.assertIn(f"BVCell Q e o p x {y} {i} ∧ "
                          f"BQSeen Q e o (BVLeft Q e o A B p F) m {i} ∧ "
                          f"¬ BVMarked Q e o p H {i}", stmt)

    def test_signed_cuts_at_the_same_remainder(self):
        part = self.source("Head").split("theorem blf_head")[0]
        self.assertIn("BOScan Q e o G o l x ∧ BOTotal Q e o G l y ∧ "
                      "am_mul Q e o z x h ∧ IntrinsicSum Q y h u ∧ am_mul Q e o p u r ∧ "
                      "am_mul Q e o s x j ∧ IntrinsicSum Q v j r", part)
        middle = self.source("Middle").split("theorem blf_whole")[0]
        self.assertIn("IntrinsicSum Q a e t ∧ IntrinsicSum Q s t p ∧ "
                      "BLfPart Q e o G p s l z u ∧ BLfPart Q e o G p s z l v ∧ "
                      "IntrinsicSum Q u m v", middle)
        edges = self.source("Edges").split(":= by")[0]
        self.assertIn("IntrinsicSum Q L M R ∧ IntrinsicSum Q R E v ∧ "
                      "am_mul Q e o k L K ∧ am_mul Q e o p K W ∧ "
                      "am_mul Q e o k E I ∧ am_mul Q e o p I J ∧ am_mul Q e o n n N ∧ "
                      "Box Q e o W N ∧ Box Q e o J N", edges)

    def test_unconditional_cut_uses_full_spacing_factor(self):
        stmt = self.statement().split("∀ i G, BORepeat")[1].split("∀ C F, BVPick")[0]
        self.assertIn("Q e o (BUCoeff Q e o A B h) i G → (∀ k,", stmt)
        self.assertNotIn("BOFades", stmt)
        self.assertNotIn("BUFree", stmt)
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ p n q a v l z X N,", stmt)
        self.assertIn("IntrinsicSum Q z l q → am_mul Q e o p v X → am_mul Q e o n n N → "
                      "∃ m Y D W, BLfMiddle Q e o G p a l z m ∧ am_mul Q e o p m Y ∧ "
                      "Whole Q e o Y ∧ IntrinsicSum Q Y D X ∧ am_mul Q e o k D W ∧ "
                      "Box Q e o W N", stmt)

    def test_every_layer_on_same_old_grid(self):
        stmt = self.statement().split("∀ j H, BORepeat")[1]
        self.assertIn("Q e o (BUCoeff Q e o A B h) j H → "
                      "(BOFades Q e o (BUCoeff Q e o A B h) j ↔", stmt)
        self.assertIn("C x → BSimRange Q e o A B h F G c l t s x y z", stmt)
        self.assertIn("BVCell Q e o p x z m → BOrLoss Q e o A B h F G c p a n", stmt)
        self.assertIn("BWnRoot Q e o c r → rc_count Q e o d → IntrinsicSum Q d r c → "
                      "BLfMiddle Q e o H p a r d u → am_mul Q e o p u V → "
                      "am_mul Q e o k V W → am_mul Q e o n n N → Box Q e o W N", stmt)
        self.assertNotIn("BUFree", stmt)

    def test_measurements_do_not_use_the_conclusion(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, forbidden in audit.INDEPENDENT.items():
            for bad in forbidden:
                with self.subTest(name=name, bad=bad):
                    key = NS + name
                    self.assertNotIn(NS + bad, scopes[key])
                    scopes[key].add(NS + bad)
                    try:
                        with self.assertRaisesRegex(ValueError, "Dependent measurements in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        scopes[key].remove(NS + bad)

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
        self.data[NS+"blf_result"][3].remove(NS+"bsim_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bsim_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bsim_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
