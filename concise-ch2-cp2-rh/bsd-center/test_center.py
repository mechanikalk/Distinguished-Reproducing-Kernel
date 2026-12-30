"""Test integer readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import check, prime_checks
import check_center as audit
from check_center import BRANCH, NS, points


class Readings(unittest.TestCase):
    def test_identities(self):
        self.assertEqual(check(), {
            "limit": 96, "curve_rows": 30, "controls": 3, "endpoints": 3168,
            "kernel_pairs": 9506, "max_kernel_error": 608384, "signed_total": -18720,
        })

    def test_prime_endpoints(self):
        self.assertEqual(prime_checks(), (340, {
            5: (5, 60, 750, 25, -2), 7: (5, 420, 8800, 7, 2),
        }))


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
        for name, bad in (("BCnAverage", "BUIndependent"), ("BCnAverage", "BOThin"),
                          ("BCnZero", "BOFades"), ("BCnPart", "BUAdvance"),
                          ("bcn_backward", "BCnZero"), ("bcn_backward", "BODiv"),
                          ("bcn_adjacent", "BUCoeff"), ("bcn_residue", "BOFades"),
                          ("bcn_decide", "BUIndependent"), ("bcn_small", "BOThin")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BCnResult", "BGrResult"), ("BCnResult", "BUIndependent"),
                           ("BCnResult", "BUAdvance"), ("BCnResult", "BUCoeff"),
                           ("BCnResult", "BORepeat"), ("BCnResult", "BOFades"),
                           ("BCnResult", "BCnLayer"), ("BCnResult", "BCnSample"),
                           ("BCnResult", "BCnMark"), ("BCnMark", "BPEven"),
                           ("BCnMark", "BVLeft"), ("BCnLayer", "BSlSlice"),
                           ("BCnAverage", "BACovers"), ("BCnAverage", "BOTotal"),
                           ("BCnZero", "BCnCovers"), ("BCnZero", "BCnPart")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_removed_proof_step(self):
        for name, dependency in (("bcn_abel", "bcn_abel_once"),
                                 ("bcn_kernel", "bcn_step"),
                                 ("bcn_adjacent", "bcn_mix"),
                                 ("bcn_adjacent", "bcn_normalize"),
                                 ("bcn_backward", "bcn_backward_run"),
                                 ("bcn_forward", "bcn_mean"),
                                 ("bcn_layer", "bsl_test"),
                                 ("bcn_sample", "bcn_cut"),
                                 ("bcn_decide", "bcn_residue"),
                                 ("bcn_marks", "bcn_small")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_supplier_change(self):
        self.data[NS+"bgr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
