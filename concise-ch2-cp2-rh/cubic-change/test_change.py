"""Rejection controls for the cubic change of coordinates ledger."""
import gzip
import json
import unittest

import check_change as check


class ChangeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())

    def test_added_premise(self):
        for entry, diagnostic in [(check.ENTRY, "Changed input"), (check.NS + "cc_exact", "Extra premise")]:
            with self.subTest(name=entry):
                doc = json.loads(self.raw)
                row = next(x for x in doc[1] if x[0] == entry)
                row[1].append(["fixed", True, "other", []])
                with self.assertRaisesRegex(ValueError, diagnostic):
                    check.inspect(json.dumps(doc))

    def test_removed_step(self):
        for step in ("cc_plane_edge", "cc_star", "cc_remark", "cc_count_push", "cc_obstruction"):
            with self.subTest(step=step):
                doc = json.loads(self.raw)
                for row in doc[0]:
                    if check.NS + step in row[3]:
                        row[3].remove(check.NS + step)
                with self.assertRaisesRegex(ValueError, "Unexpected proof dependencies"):
                    check.inspect(json.dumps(doc))

    def test_host_arithmetic(self):
        doc = json.loads(self.raw)
        next(r for r in doc[0] if r[0] == check.ENTRY)[3].append("Nat.mul")
        with self.assertRaisesRegex(ValueError, "Additional host"):
            check.inspect(json.dumps(doc))

    def test_closed_witness_without_general_result(self):
        doc = json.loads(self.raw)
        next(r for r in doc[0] if r[0] == check.MODEL)[3].remove(check.ENTRY)
        with self.assertRaisesRegex(ValueError, "closed example"):
            check.inspect(json.dumps(doc))


if __name__ == "__main__":
    unittest.main()
