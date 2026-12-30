"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_growth as audit
from check_growth import BRANCH, NS, points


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
        for name, bad in (("BKRoom", "BUFree"), ("BKMore", "BUIndependent"),
                          ("bk_room", "BOThin"), ("bk_marks", "BUCount"),
                          ("bk_margin", "BKCancel"), ("BKBalance", "BODiv"),
                          ("BKBalance", "BOThin"), ("BKBalance", "BUFree"),
                          ("BKCancel", "BKBalance"), ("BKCancel", "BKDown"),
                          ("bk_growth", "BUCoeff"), ("bk_transfer", "BKUp"),
                          ("bk_interpolate", "BOThin"), ("bk_earlier", "BKBalance"),
                          ("bk_sign", "BOThin"), ("BKQuestion", "BUClaim")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BKResult", "BVResult"), ("BKResult", "BUBSD"),
                           ("BKResult", "BKJoint"), ("BKResult", "BKGrowth"),
                           ("BKJoint", "BKMore"), ("BKJoint", "BUIndependent"),
                           ("BKJoint", "BOFades"), ("BKJoint", "BKDown"),
                           ("BKJoint", "BVOutside"), ("BKGrowth", "BKInterp"),
                           ("BKGrowth", "BKBalance"), ("BKGrowth", "BKCancel"),
                           ("BKAt", "BKStride"), ("BKInterp", "CountDivision"),
                           ("BKBalance", "BKAt"), ("BKBalance", "Box"),
                           ("BKCancel", "Smaller"), ("BKDown", "BOTotal"),
                           ("BKRoom", "BUClosed"), ("BKRoom", "BVList"),
                           ("BKMore", "BKRoom"), ("BKMarks", "BUFree"),
                           ("BKQuestion", "BOThin"), ("BKQuestion", "BKBalance")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bv_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
