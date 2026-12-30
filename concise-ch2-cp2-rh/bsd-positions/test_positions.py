"""Check the positional tests, unchanged input, dependencies and inherited proof."""
import gzip
import json
import unittest
from runpy import run_path

import check_positions as audit
from check_positions import BRANCH, NS, points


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
        self.data[NS+"bpt_result"][3].remove(NS+"bng_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bng_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bng_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Positions(unittest.TestCase):
    """These checks require only the sources and the exact finite readings."""

    def source(self, module):
        return " ".join((audit.HERE / ("BPt" + module + ".lean")).read_text().split())

    def test_two_deletions(self):
        gap = self.source("Gap").split("theorem bpt_pair")[0]
        self.assertIn("IntrinsicSum Q c r p", gap)
        self.assertIn("IntrinsicSum Q n e t ∧ IntrinsicSum Q m e u ∧ "
                      "am_mul Q e o p d l ∧ IntrinsicSum Q t l u", gap)
        self.assertIn("BOrLoss Q e o A B h F G c p a n ∧ BOrLoss Q e o A B h F G r p a m", gap)
        sums = self.source("Sums").split(":= by")[0]
        for index in ("t", "u"):
            self.assertIn("CountRead Q e o (fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i "
                          + index + ")", sums)
        self.assertIn("SameRow Q b j ∧ am_mul Q e o p d l ∧ IntrinsicSum Q z l y ∧ "
                      "IntrinsicSum Q t l u", sums)

    def test_signed_orientation_and_width(self):
        mark = self.source("Mark").split("theorem bpt_align")[0]
        self.assertIn("BVCell Q e o p x z t ∧ SameRow Q d q", mark)
        self.assertIn("BVCell Q e o p x y t ∧ IntrinsicSum Q d q o", mark)
        seen = mark.split("def BPtSeen")[1]
        self.assertIn("∃ z k, IntrinsicSum Q y z o ∧ rc_count Q e o k ∧ ¬ SameRow Q k o ∧ "
                      "∀ v, ZRational Q e o v → BPoClear Q e o j v → "
                      "∀ b, rc_count Q e o b → BVOutside Q e o (fun p =>", seen)
        self.assertIn("BPtMark Q e o A B h F G x y z c p a n d q ∧ "
                      "am_mul Q e o k d l ∧ Within Q e o p l ∧ ¬ BVAt Q e o p v q", seen)
        for name in ("BUPoint", "BPoAt", "BUFree", "BUIndependent", "BOFades"):
            self.assertNotIn(name + " Q e o", seen)

    def test_signed_discrepancy(self):
        error = self.source("Error").split(":= by")[0]
        self.assertIn("BKAt Q e o H n p v → BOTotal Q e o H c u → "
                      "am_mul Q e o d v x → am_mul Q e o p u y → am_mul Q e o d y z", error)
        self.assertIn("∃ r t, IntrinsicSum Q x r z ∧ am_mul Q e o k r t ∧ Box Q e o t s", error)
        self.assertNotIn("BOThin", error)
        plain = self.source("Test").split(":= by")[0]
        self.assertIn("BPtGap Q e o A B h F G c p a n d → BKAt Q e o H n p v → "
                      "am_mul Q e o d v x → am_mul Q e o k x y → "
                      "am_mul Q e o n n s → Box Q e o y s", plain)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ↔ BPtSmall Q e o A B h F G H", plain)
        self.assertNotIn("BUIndependent", plain)

    def test_same_candidate_through_interval(self):
        room = self.source("Room").split("theorem bpt_room")[0]
        self.assertIn("∀ l t, rc_count Q e o l → rc_count Q e o t → "
                      "∃ x y z, BUSpan Q e o A B C u x ∧ ¬ C x ∧ ¬ BUSpan Q e o A B C x u", room)
        self.assertIn("BPtSeen Q e o A B h j F G x y ∧ ∀ c, rc_count Q e o c → "
                      "¬ SameRow Q c o → Within Q e o b c → Within Q e o c l → "
                      "∃ p a n d r, ¬ Within Q e o p t ∧ "
                      "BPtMark Q e o A B h F G x y z c p a n d d ∧ "
                      "am_mul Q e o j d r ∧ Within Q e o p r", room)
        step = self.source("Step").split("theorem bpt_step")[0]
        self.assertIn("¬ C x ∧ ∀ u, BUSpan Q e o A B C x u → ¬ C u → "
                      "BPtRoom Q e o A B h j C F G u", step)

    def test_conditional_joint_bound(self):
        joint = self.source("Joint").split(":= by")[0]
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ x y z c p a n d v r t s,", joint)
        self.assertIn("BPtSeen Q e o A B h j F G x y → "
                      "BPtMark Q e o A B h F G x y z c p a n d d → BKAt Q e o H n p v → "
                      "am_mul Q e o d v r → am_mul Q e o k r t → am_mul Q e o n n s → "
                      "Box Q e o t s", joint)
        self.assertIn("(room : BPtRoom Q e o A B h j C F G u) : "
                      "BOFades Q e o (BUCoeff Q e o A B h) l ↔ BPtCheck Q e o A B h j C F G H u", joint)
        rank = self.source("Rank")
        self.assertIn("BUIndependent Q e o A B l ↔ ∃ C F x, BVPick Q e o A B i C F ∧ "
                      "BULive Q e o A B x ∧ BPtStep Q e o A B h j C F G x", rank)

    def test_same_candidate_and_cube(self):
        self.assertIn("BPtSeen Q e o A B h j F G x y ↔ BUPoint Q e o A B x y ∧ "
                      "BPoAt Q e o j j x ∧ BVFresh Q F x", self.source("Fresh"))
        self.assertIn("∀ x y, V x y → ∃ z c a n d q, IntrinsicSum Q y z o ∧ "
                      "Within Q e o b c ∧ BPtMark Q e o A B h (fun _ _ => False) "
                      "(BUCoeff Q e o A B h) x y z c p a n d q ∧ ¬ BVAt Q e o p v q",
                      self.source("Corners"))
        cube = self.source("Cube").split("(chain : BUChain Q e o A B l C) : ")[1].split(" := by")[0]
        self.assertIn(cube, self.source("Return").split("theorem bpt_result")[0])
        self.assertIn("∀ v b, ZRational Q e o v → BPoClear Q e o j v → rc_count Q e o b → "
                      "BVOutside Q e o (fun p => BInGrid Q e o A B h l r t V G p ∧ "
                      "BPtMarks Q e o A B h V v b p)", cube)

    def test_one_direction_same_observations(self):
        single = self.source("Single").split("theorem bpt_single ")[1].split(" := by")[0]
        for name in ("BUChain", "BUFree", "BInPoles", "BOFades", "BOThin", "BPtSmall"):
            self.assertNotIn(name, single)
        rhs = single.split("(il : IntrinsicSum Q i e l) : ")[1]
        self.assertTrue(rhs.startswith("BUIndependent Q e o A B e ↔ ∃ F V s t r G, "))
        self.assertIn(rhs, self.source("Return").split("theorem bpt_result")[0])
        suffix = "rpow_at Q e o j i r ∧"
        cube = self.source("Cube").split("(chain : BUChain Q e o A B l C) : ")[1].split(" := by")[0]
        self.assertEqual(rhs.split(suffix)[1], cube.split(suffix)[1])

    def test_public_result(self):
        stmt = self.source("Return").split("theorem bpt_result")[0]
        self.assertIn("BNgResult Q e o K L ∧", stmt)
        self.assertIn("∀ A B, Whole Q e o A → Whole Q e o B → "
                      "∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → "
                      "∃ j, IntrinsicSum Q e e j ∧ CountPrime Q e o j", stmt)
        self.assertIn("BUIndependent Q e o A B e ↔ "
                      "∃ x y, BPtSeen Q e o A B h j (fun _ _ => False) (BUCoeff Q e o A B h) x y", stmt)
        self.assertIn("BPtRoom Q e o A B h j C F G u → "
                      "(BOFades Q e o (BUCoeff Q e o A B h) l ↔ BPtCheck Q e o A B h j C F G H u)", stmt)
        self.assertIn("∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →", stmt)
        self.assertIn("BUIndependent Q e o A B l ↔ ∃ C F x, BVPick Q e o A B i C F ∧ "
                      "BULive Q e o A B x ∧ BPtStep Q e o A B h j C F G x", stmt)
        self.assertIn("∀ F, BVList Q e o A B i F →", stmt)
        self.assertIn("∀ l H, BORepeat Q e o (BUCoeff Q e o A B h) l H → "
                      "(BOFades Q e o (BUCoeff Q e o A B h) l ↔ BPtSmall Q e o A B h F G H)", stmt)

    def test_finite_diagnostics(self):
        samples = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(samples["check"](), (136, 3014, 12056, 22))


if __name__ == "__main__":
    unittest.main()
