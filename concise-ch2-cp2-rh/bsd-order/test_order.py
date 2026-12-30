"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

import check_order as audit
from check_order import BRANCH, NS, points
from readings import Readings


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
        for name, bad in (("BOIndependent", "BOFades"), ("BOEscape", "BOIndependent"),
                          ("BOFades", "BOIndependent"), ("BOThin", "BORepeat"),
                          ("BORepeat", "BOTotal"), ("BOScan", "BXProduct"),
                          ("BORuleClaim", "BXProduct"), ("BOStepClaim", "BOFades"),
                          ("bo_arithmetic", "BOThin"), ("bo_recover", "BXRule"),
                          ("bo_replace", "BOChoice"), ("bo_reading", "BOClaim"),
                          ("bo_bound", "BORepeat")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BOResult", "BTResult"), ("BOResult", "BOOrder"),
                           ("BOOrder", "BOBound"), ("BOOrder", "BOReading"),
                           ("BOOrder", "BOClaim"), ("BOOrder", "BORuleClaim"),
                           ("BOOrder", "BOStepClaim"), ("BOArithmetic", "BOChoice"),
                           ("BOBound", "DivisorRead"), ("BOReading", "BOFades"),
                           ("BOReading", "BQCount"), ("BOChain", "BNLift"),
                           ("BOChain", "BOLeft"), ("BOChain", "BORight"),
                           ("BOThin", "Box"), ("BOThin", "Within"),
                           ("BOClaim", "BOIndependent"), ("BOClaim", "BOFades"),
                           ("BOClaim", "BXProduct"), ("BOStepClaim", "BODiv")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bt_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
