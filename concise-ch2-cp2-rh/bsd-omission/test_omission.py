"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_omission as audit
from check_omission import BRANCH, NS, points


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
        for name, bad in (("BEFilter", "BOThin"), ("BEFilter", "BUCoeff"),
                          ("BEAfter", "BOFades"), ("BEAfter", "BEFilter"),
                          ("be_stride", "BOThin"), ("be_pass", "BUCount"),
                          ("be_total", "BEAfter"), ("be_trace", "BOFades"),
                          ("be_invert", "BORepeat"), ("be_fades", "BUIndependent"),
                          ("be_column", "BOThin"), ("BECommon", "BUMask"),
                          ("be_omit", "BVPick"), ("BEFit", "BVOutside"),
                          ("BEFit", "BOThin"), ("BEWitness", "BUIndependent"),
                          ("BEWitness", "BOFades"), ("be_length", "BOThin"),
                          ("BEQuestion", "BUBSD")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BEResult", "BLResult"), ("BEResult", "BUBSD"),
                           ("BEResult", "BETheory"), ("BEResult", "BECurve"),
                           ("BETheory", "BEFilter"), ("BETheory", "BEEq"),
                           ("BETheory", "BOThin"), ("BETheory", "BODiv"),
                           ("BETheory", "BOFades"), ("BETheory", "BKAt"),
                           ("BECurve", "BECommon"), ("BECurve", "BUIndependent"),
                           ("BECurve", "BOFades"), ("BECurve", "BEClean"),
                           ("BECurve", "BEWitness"), ("BECurve", "BUClaim"),
                           ("BEFilter", "BKStride"), ("BEBox", "Box"),
                           ("BEAfter", "BEBox"), ("BECommon", "BVOutside"),
                           ("BECommon", "BUCount"), ("BEFit", "BVTally"),
                           ("BEWitness", "BVPick"), ("BEWitness", "BEFit"),
                           ("BEClean", "BOFades"), ("BEClean", "BOThin"),
                           ("BEQuestion", "BOThin"), ("BEQuestion", "BEWitness")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bl_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
