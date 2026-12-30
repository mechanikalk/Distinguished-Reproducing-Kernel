"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import Readings
import check_cube as audit
from check_cube import BRANCH, NS, points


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
        for name, bad in (("BCuChord", "BOThin"), ("BCuList", "BUFree"),
                          ("BCuCorners", "BCuList"), ("BCuCorners", "BVPick"),
                          ("BCuCorners", "BUCount"), ("BCuTrace", "BUCoeff"),
                          ("BCuTrace", "BUCount"), ("BCuTrace", "BVPick"),
                          ("bcu_count", "BOFades"), ("bcu_swap", "BCuList"),
                          ("bcu_control", "BUIndependent"), ("bcu_output", "BUFree"),
                          ("bcu_secant", "BUMask"), ("bcu_recover", "BUFree"),
                          ("bcu_loss", "BUIndependent"), ("bcu_balance", "BOFades"),
                          ("bcu_reading", "BUClaim"), ("bcu_signed", "BUAdvance")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BCuResult", "BSpResult"), ("BCuResult", "BUMask"),
                           ("BCuResult", "BUIndependent"), ("BCuResult", "BVPick"),
                           ("BCuJoint", "BCuList"), ("BCuJoint", "BCuCorners"),
                           ("BCuJoint", "BCuOutput"), ("BCuOutput", "BCuGrid"), ("BCuJoint", "BCuMember"),
                           ("BCuOutput", "BOFades"), ("BCuOutput", "BUCoeff"),
                           ("BCuOutput", "BSpSame"), ("BCuOutput", "BCuReading"),
                           ("BCuCorners", "BUFree"), ("BCuCorners", "BUSpan"),
                           ("BCuCorners", "BCuDouble"), ("BCuSide", "BCuChord"),
                           ("BCuControl", "BUFree"), ("BCuControl", "BCuOutput"),
                           ("BCuTrace", "BVLeft"), ("BCuList", "BCuFresh"),
                           ("BCuReading", "BBEdges"), ("BCuReading", "BOAgree"),
                           ("BCuReading", "BOFades"), ("BCuBalance", "BLRest"),
                           ("BCuBalance", "BOTotal"), ("BCuBalance", "BLWeight")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bsp_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
