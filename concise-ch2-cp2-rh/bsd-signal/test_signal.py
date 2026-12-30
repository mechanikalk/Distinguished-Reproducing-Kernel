"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_signal as audit
from check_signal import BRANCH, NS, points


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

    def test_dependent_measurements(self):
        for name, bad in (("BSgRealize", "BUIndependent"),
                          ("BSgRealize", "BOFades"),
                          ("BSgRealize", "BOThin"),
                          ("BSgRealize", "BUCoeff"),
                          ("BSgRealize", "BUChain"),
                          ("BSgBuild", "BVPick"),
                          ("BSgBuild", "BUFree"),
                          ("BSgBuild", "BORepeat"),
                          ("BSgMeet", "BUFree"),
                          ("BSgMeet", "BMoMeet"),
                          ("BSgFresh", "BUFree"),
                          ("BSgFresh", "BOThin"),
                          ("BSgAt", "BUIndependent"),
                          ("BSgAt", "BOThin"),
                          ("bsg_fit", "BUFree"),
                          ("bsg_fit", "BOFades"),
                          ("bsg_rank", "BOThin"),
                          ("bsg_rank", "BOFades"),
                          ("bsg_many", "BOFades"),
                          ("bsg_slices", "BUFree"),
                          ("bsg_difference", "BUIndependent"),
                          ("bsg_moving", "BSgFit"),
                          ("bsg_later", "BUCoeff")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BSgResult", "BRvResult"),
                           ("BSgResult", "BSgSeed"),
                           ("BSgResult", "BUBSD"),
                           ("BSgResult", "BSgClaim"),
                           ("BSgResult", "BUIndependent"),
                           ("BSgResult", "BUCoeff"),
                           ("BSgResult", "BSgRealize"),
                           ("BSgResult", "BSgBuild"),
                           ("BSgResult", "BSgCube"),
                           ("BSgResult", "BSgMoving"),
                           ("BSgResult", "BMoGap"),
                           ("BSgResult", "BRvCross"),
                           ("BSgSeed", "BSgFresh"),
                           ("BSgSeed", "BSgFit"),
                           ("BSgClaim", "BSgRealize"),
                           ("BSgClaim", "BOThin"),
                           ("BSgRealize", "BSgBuild"),
                           ("BSgRealize", "BSgFit"),
                           ("BSgBuild", "BSgMeet"),
                           ("BSgBuild", "BVInsert"),
                           ("BSgBuild", "BUSpan"),
                           ("BSgMeet", "BPoAt"),
                           ("BSgMeet", "BSgFresh"),
                           ("BSgFresh", "BCuList"),
                           ("BSgFresh", "BSgFit"),
                           ("BSgFresh", "BVInsert"),
                           ("BSgAt", "BVTally"),
                           ("BSgAt", "BOTotal"),
                           ("BSgAt", "BSpSlice"),
                           ("BSgAt", "BPEven"),
                           ("BSgCompare", "BVMarked"),
                           ("BSgCompare", "BSgAt"),
                           ("BSgCompare", "BVInsert"),
                           ("BSgCube", "BSgCompare"),
                           ("BSgCube", "BCuCorners"),
                           ("BSgCube", "BSzGrid"),
                           ("BSgCube", "BSgMoving"),
                           ("BSgCube", "BSgInside"),
                           ("BSgMoving", "BOFades"),
                           ("BSgMoving", "BSlSlice"),
                           ("BSgMoving", "BOTotal"),
                           ("BSgMoving", "BACovers"),
                           ("BSgMoving", "Smaller")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_preceding_result_removed(self):
        # This removal disconnects inherited proofs before route checks.
        self.data[NS+"bsg_result"][3].remove(NS+"brv_result")
        self.rejected("Wrong closure")

    def test_removed_proof_step(self):
        for name, dependency in (("bsg_result", "bsg_rank"),
                                 ("bsg_result", "bsg_cube"),
                                 ("bsg_result", "bsg_seed"),
                                 ("bsg_result", "bsg_difference"),
                                 ("bsg_result", "bsg_bridge"),
                                 ("bsg_claim", "bsg_rank"),
                                 ("bsg_claim", "bo_replace"),
                                 ("bsg_rank", "bsg_build"),
                                 ("bsg_rank", "bsg_fit"),
                                 ("bsg_meet", "bmo_after"),
                                 ("bsg_meet", "bsg_fresh"),
                                 ("bsg_fresh", "bsg_include"),
                                 ("bsg_fresh", "bsg_supply"),
                                 ("bsg_fresh", "bsg_outside"),
                                 ("bsg_gap", "bcu_loss"),
                                 ("bsg_gap", "bsg_balance"),
                                 ("bsg_gap", "bsg_test"),
                                 ("bsg_gap", "bcn_residue_cover"),
                                 ("bsg_gap", "bcn_average_read"),
                                 ("bsg_cube", "bcu_joint"),
                                 ("bsg_cube", "bsg_compare"),
                                 ("bsg_cube", "bsg_avoid"),
                                 ("bsg_cube", "bsz_cube"),
                                 ("bsg_cube", "bsg_moving"),
                                 ("bsg_compare", "bsg_separate"),
                                 ("bsg_compare", "bsg_equal"),
                                 ("bsg_compare", "bsg_all"),
                                 ("bsg_compare", "bsg_same_tally"),
                                 ("bsg_moving", "bsg_late"),
                                 ("bsg_moving", "bsg_slices"),
                                 ("bsg_later", "bsg_lower"),
                                 ("bsg_later", "bsg_negative"),
                                 ("bsg_lower", "bsg_subtract"),
                                 ("bsg_lower", "bsg_factor"),
                                 ("bsg_slices", "bsg_later"),
                                 ("bsg_slices", "bsl_active"),
                                 ("bsg_difference", "bsg_later"),
                                 ("bsg_difference", "bmo_read")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"brv_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"brv_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
