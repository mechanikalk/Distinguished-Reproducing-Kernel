"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_intersections as audit
from check_intersections import BRANCH, NS, points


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
        for name, bad in (("BInLast", "BUIndependent"),
                          ("BInWeights", "BOFades"),
                          ("bin_insert", "BUCoeff"),
                          ("BInJump", "BUFree"),
                          ("BInPass", "BPoAt"),
                          ("bin_delta", "BUFree"),
                          ("bin_edge", "BUCoeff"),
                          ("bin_face", "BOThin"),
                          ("bin_fade", "BUFree"),
                          ("bin_poles", "BUCoeff"),
                          ("bin_deepen", "BUMask"),
                          ("bin_layer_rule", "BUChain"),
                          ("bin_reach", "BOFades"),
                          ("bin_poles_step", "BInStack"),
                          ("bin_nested", "BUChain"),
                          ("BInNested", "BInPoles"),
                          ("bin_comparison", "BUIndependent"),
                          ("BInComparison", "BUFree"),
                          ("BInGrid", "BInPoles"),
                          ("bin_pair", "BOThin")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BInResult", "BPoResult"),
                           ("BInResult", "BInReach"),
                           ("BInResult", "BInLayer"),
                           ("BInLayer", "BUFree"),
                           ("BInReach", "BUSpan"),
                           ("BInResult", "BInSeed"),
                           ("BInResult", "BInJoint"),
                           ("BInResult", "BInControl"),
                           ("BInResult", "BUChain"),
                           ("BInResult", "BUCoeff"),
                           ("BInResult", "BORepeat"),
                           ("BInSeed", "BSDCubic"),
                           ("BInPoles", "BUFree"),
                           ("BInPoles", "BCuDouble"),
                           ("BInNested", "BUSpan"),
                           ("BInControl", "BInComparison"),
                           ("BInJoint", "BInComparison"),
                           ("BInComparison", "BPoRatio"),
                           ("BInComparison", "BInGrid"),
                           ("BInGrid", "BVLeft"),
                           ("BInGrid", "BUCount"),
                           ("BInGrid", "BInFace"),
                           ("BInLaw", "BOFades"),
                           ("BInLaw", "BInWeights"),
                           ("BInWeights", "BInLast"),
                           ("BInWeights", "BInJump"),
                           ("BInJump", "BOTotal"),
                           ("BInRead", "BInEdge"),
                           ("BInFace", "BSlSlice"),
                           ("BInFace", "BSpRough"),
                           ("BInPass", "BOScan")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_removed_proof_step(self):
        for name, dependency in (("bin_seed", "bin_control"),
                                 ("bin_reach", "bin_deepen"),
                                 ("bin_reach", "bpo_span"),
                                 ("bin_deepen", "bin_cross"),
                                 ("bin_cross", "bin_layer_line"),
                                 ("bin_layer_line", "bin_layer_sum"),
                                 ("bin_layer_sum", "bin_odd_add"),
                                 ("bin_odd_add", "bpo_crowd_label"),
                                 ("bin_layer_rule", "bin_layer_span"),
                                 ("bin_nested", "bin_nested_side"),
                                 ("bin_nested_side", "bcu_outside"),
                                 ("bin_poles", "bin_poles_step"),
                                 ("bin_poles_step", "bu_replace"),
                                 ("bin_comparison", "bpo_ratio"),
                                 ("bin_comparison", "bcu_output"),
                                 ("bin_comparison", "bin_grid"),
                                 ("bin_grid", "bin_label"),
                                 ("bin_comparison", "bin_read"),
                                 ("bin_double", "bin_early"),
                                 ("bin_threshold", "bin_double"),
                                 ("bin_edge_step", "bin_linear_pass"),
                                 ("bin_edge_step", "bin_split"),
                                 ("bin_edge", "bin_commute"),
                                 ("bin_face", "bsl_endpoint"),
                                 ("bin_face", "bin_linear_total"),
                                 ("bin_read", "bin_visible"),
                                 ("bin_fade", "bin_fade_shift"),
                                 ("bin_insert", "bin_insert_at"),
                                 ("bin_insert", "bin_follow"),
                                 ("bin_weights", "bin_jump"),
                                 ("bin_powers", "bin_power_at"),
                                 ("bin_powers", "bin_later"),
                                 ("bin_delta", "bin_pass_add"),
                                 ("bin_pair", "bin_square"),
                                 ("bin_pair", "bin_mixed")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_supplier_change(self):
        self.data[NS+"bpo_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
