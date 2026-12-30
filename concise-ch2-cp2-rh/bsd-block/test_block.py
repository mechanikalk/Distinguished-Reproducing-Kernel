"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_block as audit
from check_block import BRANCH, NS, points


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
        for name, bad in (("BBLabel", "BUCoeff"), ("BBImage", "BUError"),
                          ("BBHit", "BUHit"), ("BBSection", "BUPoint"),
                          ("bb_unique", "BBLabel"), ("BBEdges", "BUCoeff"),
                          ("BBFactors", "BLWeight"), ("BBFactors", "BUCoeff"),
                          ("BBRate", "BUIndependent"), ("BBCube", "BBLocal"),
                          ("BBMiddle", "BOFades"), ("BBMiddle", "BBNegligible"),
                          ("BBGrowth", "BUChain"), ("BBNegligible", "BOThin"),
                          ("bb_lower", "BUCoeff"), ("bb_global", "BBRate"),
                          ("bb_factor", "BUFree"), ("bb_initial", "BOThin"),
                          ("bb_middle", "BUCoeff"), ("bb_marks", "BOFades"),
                          ("bb_growth", "BBMiddle")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BBResult", "BBProjection"), ("BBResult", "BBReflect"),
                           ("BBProjection", "BOAgree"), ("BBProjection", "BOFades"),
                           ("BBProjection", "BBEdges"), ("BBProjection", "BUPoint"),
                           ("BBLabel", "CountRead"), ("BBSection", "BBImage"),
                           ("BBResult", "BAResult"), ("BBResult", "BUMask"),
                           ("BBResult", "BORepeat"), ("BBResult", "BUCoeff"),
                           ("BBResult", "BBLayer"), ("BBLayer", "BOFades"),
                           ("BBLayer", "BUIndependent"), ("BBLayer", "BBGrowth"),
                           ("BBLayer", "BBMiddle"), ("BBLayer", "BBFactors"),
                           ("BBLayer", "BBCube"), ("BBLayer", "BBNegligible"),
                           ("BBGrowth", "CountDvd"), ("BBGrowth", "BLRest"),
                           ("BBGrowth", "BLWeight"), ("BBGrowth", "BOTotal"),
                           ("BBMiddle", "BLRest"), ("BBMiddle", "BLIndex"),
                           ("BBMiddle", "Box"), ("BBNegligible", "Within"),
                           ("BBRate", "BLWeight"), ("BBValue", "CountDvd")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"ba_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
