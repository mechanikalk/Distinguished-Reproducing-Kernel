"""Test rational readings and the audited Lean dependency graph separately."""
import gzip
import json
import unittest

from readings import check, moving, ratios
import check_poles as audit
from check_poles import BRANCH, NS, points


class Readings(unittest.TestCase):
    def test_moving(self):
        self.assertEqual(moving(), (192, 350676480, 50016))

    def test_exact_ratios(self):
        self.assertEqual(ratios(), (7, 119, 1799, 1204, 15379))

    def test_lines(self):
        self.assertEqual(check(), {
            "secants": 548, "closed": 12, "collisions": 5, "strict": 11,
            "vertical": 6, "example": ("1/4", "3"),
        })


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
        for name, bad in (("BPoAt", "BUFree"), ("BPoFamily", "BUChain"),
                          ("BPoPoint", "BUIndependent"), ("BPoFound", "BUMask"),
                          ("BPoWitness", "BUFree"), ("bpo_closed", "BUCoeff"),
                          ("bpo_free", "BUMask"), ("bpo_extract", "BUIndependent"),
                          ("bpo_span", "BOThin"), ("bpo_first", "BOFades"),
                          ("bpo_relative", "BUCoeff"), ("BPoRatio", "BOFades"),
                          ("bpo_positive", "BUIndependent"), ("bpo_window", "BOThin"),
                          ("bpo_exact", "BUFree"), ("bpo_column", "BOThin"),
                          ("bpo_ratio_square", "BUMask"), ("bpo_even_power", "BUPoint"),
                          ("BPoMoving", "BUIndependent"), ("BPoWindow", "BOFades")):
            with self.subTest(name=name, bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BPoResult", "BCnResult"), ("BPoResult", "BUIndependent"),
                           ("BPoResult", "BUAdvance"), ("BPoResult", "BUCoeff"),
                           ("BPoResult", "BORepeat"), ("BPoResult", "BPoEight"),
                           ("BPoResult", "BPoWitness"), ("BPoResult", "BCnSample"),
                           ("BPoResult", "BPoFound"), ("BPoFound", "BULine"),
                           ("BPoAt", "BPEven"), ("BPoFamily", "BULive"),
                           ("BPoWitness", "BUSpan"), ("BPoWitness", "BPoAt"),
                           ("BPoEight", "BSDCubic"), ("BPoEight", "BUIndependent"),
                           ("BPoMoving", "BPoRatio"), ("BPoMoving", "BPoWindow"),
                           ("BPoWindow", "BSlSlice"), ("BPoRatio", "BPEven"),
                           ("BPoRatio", "BUSpan"), ("BPoResult", "BOFades")):
            with self.subTest(name=name, part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index, NS+part)

    def test_removed_proof_step(self):
        for name, dependency in (("bpo_line", "bpo_cross"),
                                 ("bpo_line", "bpo_vieta"),
                                 ("bpo_tangent", "bpo_tangent_clear"),
                                 ("bpo_free", "bpo_drop"),
                                 ("bpo_pair", "bpo_mask"),
                                 ("bpo_extract", "bpo_pair"),
                                 ("bpo_extract", "bpo_crowd"),
                                 ("bpo_span", "bpo_back"),
                                 ("bpo_relative", "bpo_witness"),
                                 ("bpo_first", "bpo_extract"),
                                 ("bpo_eight", "bpo_regular"),
                                 ("bpo_ratio", "bpo_tangent"),
                                 ("bpo_moving", "bpo_column"),
                                 ("bpo_column", "bpo_ratio_square"),
                                 ("bpo_even_power", "bpo_odd_square"),
                                 ("bpo_exact", "bpo_ratio_grow"),
                                 ("bpo_exact", "bpo_split"),
                                 ("bpo_moving", "bpo_window"),
                                 ("bpo_window", "bpo_positive"),
                                 ("bpo_window", "bpo_rough")):
            with self.subTest(name=name, dependency=dependency):
                deps = self.data[NS+name][3]
                idx = deps.index(NS+dependency)
                deps.pop(idx)
                try:
                    self.rejected("Missing supplier|helper unused by the general theorem")
                finally:
                    deps.insert(idx, NS+dependency)

    def test_supplier_change(self):
        self.data[NS+"bcn_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
