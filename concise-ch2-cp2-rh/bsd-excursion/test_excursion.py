"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_excursion as audit
from check_excursion import BRANCH, NS, points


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
        for name, bad in (("BExChecks", "BUIndependent"),
                          ("BExChecks", "BVPick"),
                          ("BExChecks", "BUFree"),
                          ("BExChecks", "BSgMeet"),
                          ("BExChecks", "BInNested"),
                          ("bex_compare", "BUFree"),
                          ("BExHit", "BUIndependent"),
                          ("BExHit", "BOThin"),
                          ("BExHit", "BOFades"),
                          ("BExHit", "BUCoeff"),
                          ("BExGap", "BUChain"),
                          ("BExGap", "BOFades"),
                          ("BExGap", "BOThin"),
                          ("BExRoom", "BOThin"),
                          ("BExRoom", "BUCoeff"),
                          ("BExCell", "BUIndependent"),
                          ("BExCell", "BOThin"),
                          ("BExCell", "BOFades"),
                          ("bex_cell", "BOThin"),
                          ("bex_cell", "BOFades"),
                          ("bex_force", "BOThin"),
                          ("bex_force", "BOFades"),
                          ("bex_force", "BUCoeff"),
                          ("bex_force", "BUIndependent"),
                          ("bex_window", "BOThin"),
                          ("bex_window", "BUCoeff"),
                          ("bex_follow", "BOFades"),
                          ("bex_back", "BOThin"),
                          ("bex_back", "BOFades"),
                          ("BExRecur", "BOThin"),
                          ("BExRecur", "BUIndependent"),
                          ("bex_follow", "BUIndependent"),
                          ("bex_slices", "BUFree"),
                          ("bex_slices", "BUIndependent"),
                          ("bex_joint", "BUIndependent"),
                          ("bex_joint", "BSgRealize")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BExResult", "BExChecks"),
                           ("BExResult", "BExControl"),
                           ("BExControl", "BInNested"),
                           ("BExControl", "BSgMeet"),
                           ("BExControl", "BSgFresh"),
                           ("BExControl", "BSgFit"),
                           ("BExChecks", "BCnSample"),
                           ("BExChecks", "BVList"),
                           ("BExChecks", "BSgFit"),
                           ("BExChecks", "BExJoint"),
                           ("BExChecks", "BSgCompare"),
                           ("BExChecks", "BSzGrid"),
                           ("BExResult", "BSgResult"),
                           ("BExResult", "BUBSD"),
                           ("BExResult", "BSgClaim"),
                           ("BExResult", "BExRoom"),
                           ("BExResult", "BExHit"),
                           ("BExResult", "BExCube"),
                           ("BExResult", "BExJoint"),
                           ("BExResult", "BUIndependent"),
                           ("BExResult", "BSgRealize"),
                           ("BExResult", "BOThin"),
                           ("BExResult", "BOFades"),
                           ("BExResult", "BUCoeff"),
                           ("BExResult", "BORepeat"),
                           ("BExResult", "BODiv"),
                           ("BExResult", "BExRecur"),
                           ("BExCube", "BVPick"),
                           ("BExCube", "BCuCorners"),
                           ("BExCube", "BCuList"),
                           ("BExCube", "BSgCompare"),
                           ("BExCube", "BSzGrid"),
                           ("BExCube", "BExJoint"),
                           ("BExJoint", "BExCell"),
                           ("BExJoint", "BExAt"),
                           ("BExJoint", "BExGap"),
                           ("BExJoint", "BExRoom"),
                           ("BExJoint", "BACovers"),
                           ("BExJoint", "CountDvd"),
                           ("BExJoint", "BUCoeff"),
                           ("BExJoint", "BOFades"),
                           ("BExJoint", "BSlSlice"),
                           ("BExJoint", "Whole"),
                           ("BExCell", "BVTally"),
                           ("BExCell", "BUCount"),
                           ("BExCell", "BSlFirst"),
                           ("BExCell", "Smaller"),
                           ("BExAt", "BCnPart"),
                           ("BExAt", "BCnCovers"),
                           ("BExAt", "BOScan"),
                           ("BExAt", "Box"),
                           ("BExAt", "BOFades"),
                           ("BExAbove", "BOTotal"),
                           ("BExRecur", "BExAbove"),
                           ("BExAt", "BExHit"),
                           ("BExRoom", "Within"),
                           ("BExHit", "BOTotal"),
                           ("BExHit", "Smaller"),
                           ("BExGap", "BOTotal"),
                           ("BExGap", "Smaller")):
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
        self.data[NS+"bex_result"][3].remove(NS+"bsg_result")
        self.rejected("Wrong closure")

    def test_removed_proof_step(self):
        for name, dependency in (("bex_result", "bex_checks"),
                                 ("bex_result", "bex_control"),
                                 ("bex_checks", "bpo_first"),
                                 ("bex_checks", "bex_control"),
                                 ("bex_control", "bsg_meet"),
                                 ("bex_control", "bsg_outside"),
                                 ("bex_control", "bin_nested"),
                                 ("bex_control", "bex_root"),
                                 ("bex_control", "bex_compare"),
                                 ("bex_compare", "bsg_fit"),
                                 ("bex_compare", "bsg_compare"),
                                 ("bex_compare", "bsz_cube"),
                                 ("bex_compare", "bex_joint"),
                                 ("bex_result", "bex_room"),
                                 ("bex_result", "bex_force"),
                                 ("bex_result", "bsg_bridge"),
                                 ("bex_result", "bmo_reach"),
                                 ("bex_result", "bsg_rank"),
                                 ("bex_result", "bo_replace"),
                                 ("bex_result", "bex_cube"),
                                 ("bex_result", "bex_joint"),
                                 ("bex_cube", "bsg_cube"),
                                 ("bex_cube", "bex_joint"),
                                 ("bex_cube", "bsg_marks"),
                                 ("bex_joint", "bex_cell"),
                                 ("bex_joint", "bsg_moving"),
                                 ("bex_joint", "bsl_prime"),
                                 ("bex_joint", "bex_at"),
                                 ("bex_joint", "bex_gap"),
                                 ("bex_cell", "bsg_balance"),
                                 ("bex_cell", "bu_reading"),
                                 ("bex_cell", "bcu_loss"),
                                 ("bex_at", "bex_window"),
                                 ("bex_at", "bex_sign"),
                                 ("bex_at", "bex_follow"),
                                 ("bex_window", "bex_neighbor"),
                                 ("bex_window", "bcn_mass_cover"),
                                 ("bex_sign", "bex_tune"),
                                 ("bex_follow", "bex_force"),
                                 ("bex_at", "bex_later"),
                                 ("bex_later", "bex_descend"),
                                 ("bex_descend", "bex_back"),
                                 ("bex_back", "bex_seek"),
                                 ("bex_back", "bex_follow"),
                                 ("bex_seek", "bex_initial"),
                                 ("bex_seek", "bex_harmonic"),
                                 ("bex_seek", "bex_search"),
                                 ("bex_search", "bex_charge"),
                                 ("bex_charge", "bex_pair_bound"),
                                 ("bex_recur", "bex_signed"),
                                 ("bex_force", "bex_cut"),
                                 ("bex_force", "brv_pair"),
                                 ("bex_force", "bex_excess"),
                                 ("bex_force", "bex_restore"),
                                 ("bex_force", "bex_find"),
                                 ("bex_cut", "brv_prefix"),
                                 ("bex_cut", "bex_mass_low"),
                                 ("bex_cut", "bex_head"),
                                 ("bex_head", "bex_cost"),
                                 ("bex_head", "bsp_abel"),
                                 ("bex_limit", "bex_scan"),
                                 ("bex_limit", "bmo_budget"),
                                 ("bex_scan", "brv_silent"),
                                 ("bex_scan", "bmo_at"),
                                 ("bex_scan", "bmo_step"),
                                 ("bex_gap", "bex_power"),
                                 ("bex_gap", "bex_slices"),
                                 ("bex_slices", "bsl_active"),
                                 ("bex_slices", "bsg_lower"),
                                 ("bex_slices", "bex_small"),
                                 ("bex_slices", "bex_blank"),
                                 ("bex_slices", "bex_find"),
                                 ("bex_slices", "bex_rise"),
                                 ("bex_small", "ba_small"),
                                 ("bex_small", "bex_div_unit"),
                                 ("bex_rise", "bex_unit")):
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
        self.data.pop(NS+"bsg_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bsg_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
