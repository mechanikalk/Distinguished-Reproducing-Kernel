"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_tail as audit
from check_tail import BRANCH, NS, points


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
        for name, bad in (("BACharge", "BOThin"), ("BACharge", "BUCoeff"),
                          ("BAInterval", "BOFades"), ("BAUnbounded", "BAInterval"),
                          ("ba_fold", "BUCoeff"), ("ba_compare", "BOThin"),
                          ("ba_small", "BUCoeff"), ("ba_stack", "BOFades"),
                          ("ba_tail", "BUIndependent"), ("ba_tail", "BARead"),
                          ("BARead", "BUFree"), ("BASums", "BVTally"),
                          ("ba_identify", "BOFades"), ("ba_identify", "BUFree"),
                          ("ba_alternative", "BEFit"), ("BAShared", "BVPick")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BAResult", "BEResult"), ("BAResult", "BACurve"),
                           ("BACurve", "BOFades"), ("BACurve", "BATail"),
                           ("BACurve", "BASums"), ("BACurve", "BAComparison"),
                           ("BAComparison", "BVPick"), ("BAComparison", "BUFree"),
                           ("BAComparison", "BAShared"), ("BAShared", "BEFit"),
                           ("BAShared", "BARead"), ("BAShared", "BOThin"),
                           ("BAShared", "BATail"), ("BARead", "CountRead"),
                           ("BARead", "BVLeft"), ("BASums", "BVOutside"),
                           ("BATail", "BAInterval"), ("BATail", "BAUnbounded"),
                           ("BAInterval", "Smaller"), ("BAInterval", "BACharge"),
                           ("BAUnbounded", "BACovers"), ("BAUnbounded", "BOScan"),
                           ("BASmall", "BODiv"), ("BASmall", "BOTotal")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"be_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
