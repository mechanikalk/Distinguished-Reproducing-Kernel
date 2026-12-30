"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_spacing as audit
from check_spacing import BRANCH, NS, points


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
        for name, bad in (("BSpGap", "BOThin"), ("BSpSmall", "BOFades"),
                          ("BSpMix", "BUCoeff"), ("BSpSlice", "BUIndependent"),
                          ("BSpRed", "BUCoeff"), ("BSpSame", "BOFades"),
                          ("BSpNegative", "BOFades"), ("BSpRough", "BUMask"),
                          ("BSpColumn", "BUFree"), ("bsp_list", "BVPick"),
                          ("bsp_factor", "BOThin"), ("bsp_witness", "BSpSmall"),
                          ("bsp_abel", "BSpLow"), ("bsp_layer", "BSpMix"),
                          ("bsp_sufficient", "BSpNegative"), ("bsp_tail", "BUChain")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BSpResult", "BBResult"), ("BSpResult", "BUMask"),
                           ("BSpResult", "BSpTest"), ("BSpResult", "BUAdvance"),
                           ("BSpResult", "BUSpan"), ("BSpResult", "BVList"),
                           ("BSpTest", "BUCoeff"), ("BSpTest", "BOFades"),
                           ("BSpTest", "BSpSmall"), ("BSpTest", "BSpMix"),
                           ("BSpTest", "BSpRough"), ("BSpTest", "BATail"),
                           ("BSpTest", "BSpLow"), ("BSpTest", "BSpNegative"),
                           ("BSpTest", "BUIndependent"), ("BSpTest", "BVPick"),
                           ("BSpMarked", "BSpSame"), ("BSpColumn", "BEFilter"),
                           ("BSpColumn", "BVLeft"), ("BSpSame", "Within"),
                           ("BSpRed", "Smaller"), ("BSpMix", "BSpGap"),
                           ("BSpMix", "BSpSlice"), ("BSpSmall", "BACovers"),
                           ("BSpSmall", "Box"), ("BSpLow", "Smaller")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bb_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
