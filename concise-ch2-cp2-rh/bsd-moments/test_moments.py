"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_moments as audit
from check_moments import BRANCH, NS, points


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
        for name, bad in (("BMoMeet", "BOThin"),
                          ("BMoSplit", "BUCoeff"),
                          ("bmo_rank", "BMoGap"),
                          ("bmo_reflect", "BOTotal"),
                          ("BMoGap", "BOThin"),
                          ("bmo_value", "BUIndependent"),
                          ("BMoFar", "BUFree"),
                          ("BMoSide", "BOFades"),
                          ("BMoLaw", "BUCoeff"),
                          ("bmo_ordered", "BUFree"),
                          ("bmo_loss", "BUFree"),
                          ("bmo_swing", "BUFree"),
                          ("BMoRead", "BUIndependent"),
                          ("bmo_read", "BMoMeet")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BMoResult", "BUBSD"),
                           ("BMoResult", "BSzResult"),
                           ("BMoResult", "BUIndependent"),
                           ("BMoResult", "BUCoeff"),
                           ("BMoResult", "BMoRead"),
                           ("BMoResult", "BMoTest"),
                           ("BMoResult", "BMoPart"),
                           ("BMoResult", "BMoMeet"),
                           ("BMoResult", "BSlSlice"),
                           ("BMoTest", "BOThin"),
                           ("BMoTest", "BUChain"),
                           ("BMoTest", "BMoGap"),
                           ("BMoTest", "BMoMeet"),
                           ("BMoMeet", "BMoSplit"),
                           ("BMoSplit", "BUProper"),
                           ("BMoSplit", "BMoPart"),
                           ("BMoPart", "BPoFamily"),
                           ("BMoGap", "BKStride"),
                           ("BMoGap", "BSlSlice"),
                           ("BMoRead", "BOFades"),
                           ("BMoRead", "BOTotal"),
                           ("BMoRead", "BSpRough"),
                           ("BMoRead", "BMoGap"),
                           ("BMoRead", "BMoLaw"),
                           ("BMoLaw", "BMoLossAt"),
                           ("BMoLaw", "BSzRest"),
                           ("BMoLaw", "BOAgree"),
                           ("BMoLaw", "BOFades"),
                           ("BMoLaw", "BMoFar"),
                           ("BMoLaw", "BMoSide"),
                           ("BMoLossAt", "BOTotal"),
                           ("BMoFar", "Smaller"),
                           ("BMoSide", "BMoCap")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_removed_proof_step(self):
        for name, dependency in (("bmo_distinguish", "bmo_same"),
                                 ("bmo_same", "bpo_denominator"),
                                 ("bmo_result", "bmo_distinguish"),
                                 ("bmo_result", "bmo_bridge"),
                                 ("bmo_result", "bmo_reflect"),
                                 ("bmo_result", "bmo_slice"),
                                 ("bmo_result", "bsl_active"),
                                 ("bmo_bridge", "bmo_test"),
                                 ("bmo_test", "bmo_read"),
                                 ("bmo_test", "bmo_rank"),
                                 ("bmo_test", "bu_step"),
                                 ("bmo_rank", "bmo_free"),
                                 ("bmo_free", "bmo_after"),
                                 ("bmo_reflect", "bmo_deep_test"),
                                 ("bmo_deep_test", "bin_cross"),
                                 ("bmo_read", "bmo_value"),
                                 ("bmo_read", "bsl_copy"),
                                 ("bmo_read", "bsl_total"),
                                 ("bmo_read", "bpo_positive"),
                                 ("bmo_read", "bo_prime"),
                                 ("bmo_read", "bu_omit"),
                                 ("bmo_read", "bsp_split"),
                                 ("bmo_value", "bv_power"),
                                 ("bmo_value", "bmo_align"),
                                 ("bmo_law", "bmo_down"),
                                 ("bmo_law", "bmo_far"),
                                 ("bmo_law", "bmo_swing"),
                                 ("bmo_law", "bmo_ordered"),
                                 ("bmo_law", "bmo_loss"),
                                 ("bmo_swing", "bmo_cost"),
                                 ("bmo_swing", "bmo_budget"),
                                 ("bmo_swing", "bds_filter"),
                                 ("bmo_cost", "bmo_step"),
                                 ("bmo_step", "bmo_step_rise"),
                                 ("bmo_step", "bmo_step_cut"),
                                 ("bmo_charge", "bmo_at"),
                                 ("bmo_at", "bmo_max"),
                                 ("bmo_at", "bmo_scale"),
                                 ("bmo_ordered", "bmo_separate"),
                                 ("bmo_ordered", "bmo_loss_not"),
                                 ("bmo_loss", "bmo_loss_uniform"),
                                 ("bmo_loss_uniform", "bmo_loss_first"),
                                 ("bmo_separate", "bmo_loss_chain"),
                                 ("bmo_separate", "bmo_loss_step"),
                                 ("bmo_loss_step", "bmo_loss_square"),
                                 ("bmo_loss_square", "bmo_loss_interval")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_supplier_change(self):
        self.data[NS+"bsz_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
