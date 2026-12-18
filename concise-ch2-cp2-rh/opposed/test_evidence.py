"""Make sure the inventory detects missing evidence and a changed hypothesis."""
import gzip
import json
import unittest

from check_evidence import EVIDENCE, NS, report


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((EVIDENCE / "kernel.json.gz").read_bytes())

    def test_missing_theorem(self):
        data = json.loads(self.raw)
        data[1] = [r for r in data[1] if r[0] != NS + "opposed_one"]
        with self.assertRaisesRegex(ValueError, "Unrecorded theorem"):
            report(json.dumps(data).encode())

    def test_hidden_input(self):
        data = json.loads(self.raw)
        args, = [r[1] for r in data[1] if r[0] == NS + "opposed_inputs"]
        h, = [constants for n, is_proof, _, constants in args if n == "h" and is_proof]
        h.append("Contact.Match")
        with self.assertRaisesRegex(ValueError, "Changed equation"):
            report(json.dumps(data).encode())

    def test_bad_group(self):
        data = json.loads(self.raw)
        data[2][-1][1] += 1
        with self.assertRaisesRegex(ValueError, "Wrong dependency count"):
            report(json.dumps(data).encode())


if __name__ == "__main__":
    unittest.main()
