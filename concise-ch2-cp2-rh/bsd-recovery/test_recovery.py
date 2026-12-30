"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_recovery as audit
from check_recovery import BRANCH, NS, points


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
        for name, bad in (("BRvCross", "BOThin"),
                          ("BRvCross", "BUIndependent"),
                          ("BRvStable", "BOFades"),
                          ("BRvStable", "BUFree"),
                          ("BRvUniform", "BOThin"),
                          ("BRvUniform", "BUCoeff"),
                          ("BRvSaving", "BUClaim"),
                          ("brv_ordered", "BUIndependent"),
                          ("brv_reverse", "BOThin"),
                          ("brv_cross", "BMoMeet"),
                          ("brv_difference", "BUFree"),
                          ("brv_slices", "BUAdvance"),
                          ("brv_stable", "BUIndependent"),
                          ("brv_proper", "BUFree"),
                          ("brv_mean", "BMoMeet"),
                          ("brv_read", "BUCoeff")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BRvResult", "BMoResult"),
                           ("BRvResult", "BSzRest"),
                           ("BRvResult", "BInStack"),
                           ("BRvResult", "BUBSD"),
                           ("BRvResult", "BRvTest"),
                           ("BRvResult", "BUCoeff"),
                           ("BRvResult", "BOAgree"),
                           ("BRvResult", "BMoGap"),
                           ("BRvResult", "BRvRead"),
                           ("BRvResult", "BRvCross"),
                           ("BRvResult", "BSlSlice"),
                           ("BRvResult", "BORepeat"),
                           ("BRvTest", "BOThin"),
                           ("BRvTest", "BUChain"),
                           ("BRvTest", "BMoMeet"),
                           ("BRvTest", "BRvStable"),
                           ("BRvTest", "BSlSlice"),
                           ("BRvTest", "BCnAverage"),
                           ("BRvRead", "BRvSaving"),
                           ("BRvRead", "BRvUniform"),
                           ("BRvRead", "BOFades"),
                           ("BRvRead", "BCnZero"),
                           ("BRvRead", "BCnAverage"),
                           ("BRvRead", "BRvStable"),
                           ("BRvCross", "Smaller"),
                           ("BRvCross", "BOTotal"),
                           ("BRvCross", "Whole"),
                           ("BRvCut", "Within"),
                           ("BRvCut", "Smaller"),
                           ("BRvTail", "BOTotal"),
                           ("BRvBound", "Box"),
                           ("BRvUniform", "BODiv"),
                           ("BRvUniform", "BRvTail"),
                           ("BRvStable", "BRvBound"),
                           ("BRvPower", "BOTotal"),
                           ("BRvSaving", "Box")):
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
        self.data[NS+"brv_result"][3].remove(NS+"bmo_result")
        self.rejected("Wrong closure")

    def test_removed_proof_step(self):
        for name, dependency in (("brv_result", "brv_proper"),
                                 ("brv_proper", "brv_negative"),
                                 ("brv_proper", "bin_threshold"),
                                 ("brv_proper", "bsz_totals"),
                                 ("brv_result", "brv_bridge"),
                                 ("brv_result", "brv_ordered"),
                                 ("brv_result", "brv_slices"),
                                 ("brv_result", "brv_difference"),
                                 ("brv_bridge", "brv_test"),
                                 ("brv_bridge", "bmo_reach"),
                                 ("brv_test", "bu_step"),
                                 ("brv_test", "bmo_rank"),
                                 ("brv_test", "brv_layer"),
                                 ("brv_test", "brv_slice"),
                                 ("brv_test", "bu_advance"),
                                 ("brv_read", "brv_stable"),
                                 ("brv_read", "brv_mean"),
                                 ("brv_read", "brv_uniform_thin"),
                                 ("brv_read", "brv_adjacent"),
                                 ("brv_read", "brv_uniform"),
                                 ("brv_difference", "bmo_read"),
                                 ("brv_difference", "brv_gap"),
                                 ("brv_difference", "brv_crossing"),
                                 ("brv_slices", "brv_crossing"),
                                 ("brv_crossing", "brv_cross"),
                                 ("brv_cross", "bsl_pass"),
                                 ("brv_cross", "brv_reverse"),
                                 ("brv_cross", "bcn_adjacent"),
                                 ("brv_reverse", "brv_search"),
                                 ("brv_reverse", "brv_compare"),
                                 ("brv_uniform_thin", "brv_first"),
                                 ("brv_first", "brv_unscan"),
                                 ("brv_first", "bin_early"),
                                 ("brv_uniform", "brv_low"),
                                 ("brv_uniform", "brv_limit"),
                                 ("brv_limit", "brv_scan"),
                                 ("brv_scan", "brv_silent"),
                                 ("brv_scan", "bmo_step"),
                                 ("brv_stable", "brv_front"),
                                 ("brv_stable", "brv_cut"),
                                 ("brv_stable", "brv_tail"),
                                 ("brv_stable", "brv_pair"),
                                 ("brv_stable", "brv_bound"),
                                 ("brv_front", "brv_prefix"),
                                 ("brv_front", "brv_head"),
                                 ("brv_prefix", "brv_prefix_mass"),
                                 ("brv_mean", "brv_mean_zero"),
                                 ("brv_mean", "bcn_backward"),
                                 ("brv_mean", "bcn_forward")):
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
        self.data.pop(NS+"bmo_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bmo_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
