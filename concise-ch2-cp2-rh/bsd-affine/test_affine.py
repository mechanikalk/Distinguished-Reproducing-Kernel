"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_affine as audit
from check_affine import BRANCH, NS, points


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
        for name, bad in (("BLWeight", "BLReturn"), ("BLReturn", "BLWeight"),
                          ("BLWeight", "BOThin"), ("BLLayer", "BLRealize"),
                          ("bl_reproduce", "BUCount"), ("bl_climb", "BOFades"),
                          ("bl_power", "BUCoeff"), ("bl_grid_square", "BUIndependent"),
                          ("bl_drop", "BLWeight"), ("BLClose", "BOThin"),
                          ("BLClose", "BORepeat"), ("BLClose", "BVPick"),
                          ("bl_close", "BUCoeff"), ("BLRealize", "BOThin"),
                          ("BLRealize", "BUIndependent"), ("bl_realize", "BOTotal"),
                          ("bl_small", "BUCoeff"), ("bl_marks", "BUIndependent"),
                          ("BLMarks", "BOThin"), ("BLQuestion", "BUBSD")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BLResult", "BKResult"), ("BLResult", "BUBSD"),
                           ("BLResult", "BLTheory"), ("BLResult", "BLCurve"),
                           ("BLTheory", "BLReturn"), ("BLTheory", "BLWeight"),
                           ("BLTheory", "BLRest"), ("BLTheory", "BODiv"),
                           ("BLCurve", "BUCount"), ("BLCurve", "CountDvd"),
                           ("BLCompare", "BUIndependent"), ("BLCompare", "BOFades"),
                           ("BLCompare", "BLLayer"), ("BLCompare", "BVList"),
                           ("BLQuestion", "BLClose"), ("BLQuestion", "BLRealize"),
                           ("BLLayer", "BORepeat"), ("BLLayer", "BOAgree"),
                           ("BLWeight", "BOScan"), ("BLTerm", "BKStride"),
                           ("BLAffine", "BVLeft"), ("BLRealize", "BVPick"),
                           ("BLClose", "BLRest"), ("BLClose", "BLWeight"),
                           ("BLClose", "Box"), ("BLAt", "BKAt"),
                           ("BLMarks", "Box"), ("BLMarks", "BLRest"),
                           ("BLCurve", "BLMarks"), ("BLCurve", "BVPick")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bk_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
