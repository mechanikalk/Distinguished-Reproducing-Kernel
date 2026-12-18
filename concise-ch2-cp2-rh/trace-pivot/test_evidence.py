"""Negative controls for the manuscript comparison and its proof dependencies."""
import copy
import gzip
import json
import unittest

from check_evidence import EVIDENCE, NS, RH, TARGET, check_dependencies, claims


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with gzip.open(EVIDENCE / "kernel.json.gz") as stream:
            rows, arguments, cls.groups, *_ = json.load(stream)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r for r in arguments}

    def test_current(self):
        self.assertEqual(check_dependencies(self.data, self.args, self.groups)[0], 630)
        self.assertEqual(claims()[1]["mapped_including_partial"], 192)

    def test_circular(self):
        altered = dict(self.data)
        key = NS + "scaled_trace"
        altered[key] = copy.deepcopy(altered[key])
        altered[key][3].append(RH + "opposed_exists")
        with self.assertRaisesRegex(ValueError, "Unexpected scalar"):
            check_dependencies(altered, self.args, self.groups)

    def test_extra_input(self):
        altered = dict(self.args)
        altered[TARGET] = copy.deepcopy(altered[TARGET])
        altered[TARGET][1].append(["spectral", True, "other", []])
        with self.assertRaisesRegex(ValueError, "New proof premise"):
            check_dependencies(self.data, altered, self.groups)

    def test_closed_input(self):
        altered = dict(self.args)
        key = NS + "closed_inverse"
        altered[key] = copy.deepcopy(altered[key])
        altered[key][1].append(["model", True, "other", []])
        with self.assertRaisesRegex(ValueError, "Closed result"):
            check_dependencies(self.data, altered, self.groups)

    def test_lost_product(self):
        altered = dict(self.data)
        key = NS + "product_names"
        altered[key] = copy.deepcopy(altered[key])
        altered[key][4] = []
        with self.assertRaisesRegex(ValueError, "product comparison"):
            check_dependencies(altered, self.args, self.groups)


if __name__ == "__main__":
    unittest.main()
