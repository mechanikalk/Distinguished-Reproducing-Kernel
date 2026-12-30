"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_descent as audit
from check_descent import BRANCH, NS, points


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
        for name, bad in (("BDsSide", "BOThin"), ("BDsSide", "BDsFar"),
                          ("BDsSwing", "BDsSide"), ("BDsHigh", "BDsSide"),
                          ("BDsFar", "BDsSwing"), ("BDsFar", "BOFades"),
                          ("BDsPass", "BORepeat"), ("bds_swing", "BDsSide"),
                          ("bds_swing", "BUIndependent"), ("bds_down", "BUClaim"),
                          ("bds_cost", "BOThin"), ("bds_filter", "BUCoeff"),
                          ("bds_sparse", "BOFades"), ("bds_far", "BOThin")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BDsResult", "BCuResult"), ("BDsResult", "BUMask"),
                           ("BDsResult", "BDsLayer"), ("BDsResult", "BDsFar"),
                           ("BDsResult", "BDsSide"), ("BDsResult", "BACovers"),
                           ("BDsResult", "BOThin"), ("BDsResult", "BODiv"),
                           ("BDsLayer", "BOFades"), ("BDsLayer", "BUIndependent"),
                           ("BDsLayer", "BUClaim"), ("BDsLayer", "BORepeat"),
                           ("BDsLayer", "BDsFar"), ("BDsLayer", "BUCoeff"),
                           ("BDsFar", "Smaller"), ("BDsFar", "BOTotal"),
                           ("BDsFar", "Within"), ("BDsSide", "Within"),
                           ("BDsSide", "BOTotal"), ("BDsPass", "BLTerm"),
                           ("BDsHigh", "Smaller"), ("BDsSwing", "BDsHigh")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_removed_proof_step(self):
        for name, dependency in (("bds_density", "bds_harmonic"),
                                 ("bds_swing", "bds_budget"),
                                 ("bds_diff", "be_scan_hit"),
                                 ("bds_layer", "bu_advance")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_supplier_change(self):
        self.data[NS+"bcu_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
