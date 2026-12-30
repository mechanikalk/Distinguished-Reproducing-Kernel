"""Negative controls on the raw inverse, the target, and the unary bound."""
import gzip
import json
import unittest

import check_minimal as c


class MinimumTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((c.SAVED / "kernel.json.gz").read_bytes())

    def test_changed_return(self):
        first = c.FILES[0].read_text()
        last = c.FILES[6].read_text()
        c.compare_definitions(first, last)
        with self.assertRaisesRegex(ValueError, "Changed target"):
            c.compare_definitions(first.replace("Q t z", "Q z t"), last)
        with self.assertRaisesRegex(ValueError, "Changed return"):
            c.compare_definitions(first, last.replace("SameViews Q S →", ""))

    def test_assumed_contact_or_frame(self):
        for label in ("bit_boundary_exact", "bit_total", "bit_intrinsic", "bit_image", "bit_positive"):
            with self.subTest(label=label):
                doc = json.loads(self.raw)
                args = next(r[1] for r in doc[1] if r[0] == c.NS + label)
                args.append(["frame", True, "other", []])
                with self.assertRaisesRegex(ValueError, "Extra premise"):
                    c.inspect(json.dumps(doc))

    def test_decoder_importing_operations(self):
        for dep in ("am_mul", "am_star", "IntrinsicSum", "rax_solution", "bit_datum"):
            with self.subTest(dep=dep):
                data = {r[0]: r for r in json.loads(self.raw)[0]}
                key = next(k for k in data if k.endswith("." + dep))
                data[c.NS + "bit_restore"][3].append(key)
                with self.assertRaisesRegex(ValueError, "Nonrelational input"):
                    c.check_decoders(data)

    def test_removed_step(self):
        for name in ("bit_min", "bit_zero", "bit_identify", "bit_reverse", "bit_total"):
            with self.subTest(name=name):
                doc = json.loads(self.raw)
                for r in doc[0]:
                    if c.NS + name in r[3]:
                        r[3].remove(c.NS + name)
                with self.assertRaisesRegex(ValueError, "Unexpected proof dependencies"):
                    c.inspect(json.dumps(doc))

    def test_borrowed_arithmetic(self):
        doc = json.loads(self.raw)
        next(r[3] for r in doc[0] if r[0] == c.ENTRY).append("Nat.mul")
        with self.assertRaisesRegex(ValueError, "Additional host"):
            c.inspect(json.dumps(doc))


if __name__ == "__main__":
    unittest.main()
