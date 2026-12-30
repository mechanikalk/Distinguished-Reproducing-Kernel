"""Reject changes to the locked input, dependency graph and conclusions."""
import gzip
import json
import unittest

import check_saturation as audit
from check_saturation import BRANCH, NS, points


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
        for name, bad in (("BSzKeep", "BOThin"),
                          ("BSzRest", "BUIndependent"),
                          ("BSzMeet", "BUFree"),
                          ("BSzDrop", "BUFree"),
                          ("bsz_rank", "BUCoeff"),
                          ("bsz_cover", "BUFree"),
                          ("bsz_last", "BUChain"),
                          ("bsz_small", "BUCoeff"),
                          ("bsz_fades", "BUChain"),
                          ("bsz_square", "BOFades"),
                          ("bsz_escape", "BOThin"),
                          ("BSzGrid", "BUIndependent"),
                          ("bsz_grid", "BUFree")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BSzResult", "BUBSD"),
                           ("BSzResult", "BInResult"),
                           ("BSzResult", "BUIndependent"),
                           ("BSzResult", "BUCoeff"),
                           ("BSzResult", "BSzMeet"),
                           ("BSzResult", "BSzDrop"),
                           ("BSzResult", "BUChain"),
                           ("BSzResult", "BSzPivot"),
                           ("BSzResult", "BSzLaw"),
                           ("BSzResult", "BSzGrid"),
                           ("BSzLaw", "BORepeat"),
                           ("BSzLaw", "BOFades"),
                           ("BSzLaw", "BOTotal"),
                           ("BSzLaw", "BInLast"),
                           ("BSzLaw", "BSzFlat"),
                           ("BSzLaw", "BSzRest"),
                           ("BSzMeet", "BUSpan"),
                           ("BSzMeet", "CountDvd"),
                           ("BSzDrop", "BUSpan"),
                           ("BSzDrop", "BSzMeet"),
                           ("BSzFlip", "BUFree"),
                           ("BSzGrid", "BInJump"),
                           ("BSzGrid", "BSzKeep"),
                           ("BSzGrid", "BOThin"),
                           ("BSzGrid", "BVLeft"),
                           ("BSzGrid", "BSzStop"),
                           ("BSzGrid", "BUCount"),
                           ("BSzGrid", "BUCoeff"),
                           ("BSzRest", "BSzKeep"),
                           ("BSzStop", "BInPass")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_removed_proof_step(self):
        for name, dependency in (("bsz_result", "bsz_bridge"),
                                 ("bsz_result", "bsz_rank"),
                                 ("bsz_result", "bsz_law"),
                                 ("bsz_rank", "bsz_drop"),
                                 ("bsz_drop", "bsz_meet"),
                                 ("bsz_meet", "bsz_pivot_flip"),
                                 ("bsz_pivot_flip", "bin_cross"),
                                 ("bsz_pivot_flip", "bcu_exchange"),
                                 ("bsz_cover_step", "bsz_cover_parts"),
                                 ("bsz_cover_parts", "bsz_flat_space"),
                                 ("bsz_cover_parts", "bsz_flat_add"),
                                 ("bsz_cover_step", "bsz_scan_le"),
                                 ("bsz_bound", "bsz_bound_stop"),
                                 ("bsz_bound_stop", "bsz_div_step"),
                                 ("bsz_div_step", "bsz_div_power"),
                                 ("bsz_small", "bsz_weight"),
                                 ("bsz_small", "bsz_flat_thin"),
                                 ("bsz_last", "bsz_copy"),
                                 ("bsz_last", "bsz_blank"),
                                 ("bsz_last", "bin_later"),
                                 ("bsz_thin", "bin_thin"),
                                 ("bsz_fades", "bo_replace"),
                                 ("bsz_law", "bsz_last"),
                                 ("bsz_law", "bin_fade"),
                                 ("bsz_grid", "bsz_square"),
                                 ("bsz_grid", "bsz_next"),
                                 ("bsz_grid", "bsz_offset"),
                                 ("bsz_next", "bin_insert"),
                                 ("bsz_grid", "bsz_escape"),
                                 ("bsz_square", "bsz_adjacent"),
                                 ("bsz_adjacent", "bsz_power"),
                                 ("bsz_power", "bv_power")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_supplier_change(self):
        self.data[NS+"bin_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
