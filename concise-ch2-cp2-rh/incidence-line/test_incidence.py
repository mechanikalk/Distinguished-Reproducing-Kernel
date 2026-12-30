"""Exercise the dependency fences and the small exact example in README.md."""
import gzip
import json
import unittest

import check_incidence as audit


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def interior(values):
    """D*D plus z at p=1+i and z=-3, computed on the interior vertices."""
    p, adjoint, z = (1, 1), (1, -1), (-3, 0)
    edges = [minus(y, times(adjoint, x)) for x, y in zip(values, values[1:])]
    return [add(minus(left, times(p, right)), times(z, x))
            for x, left, right in zip(values[1:-1], edges, edges[1:])]


def trace(length):
    a, b, c, d = 1, 0, 0, 1
    for _ in range(length):
        a, b, c, d = -a + c, -b + d, -3 * a + c, -3 * b + d
    return a + d


class ExactTests(unittest.TestCase):
    def test_midpoint(self):
        zero, one, i = (0, 0), (1, 0), (0, 1)
        self.assertEqual(interior([zero, one, zero]), [zero])
        self.assertEqual(trace(1), 0)
        hidden = [zero, one, zero, i, zero]
        self.assertEqual(interior(hidden), [zero] * 3)
        self.assertEqual(hidden[2], zero)
        self.assertEqual(trace(2), -4)
        self.assertNotEqual(interior([zero, one, one, i, zero]), [zero] * 3)


class LedgerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        audit.inventory(cls.raw)

    def setUp(self):
        self.ledger = json.loads(self.raw)
        self.data = {r[0]: r for r in self.ledger[0]}
        self.args = {r[0]: r[1] for r in self.ledger[1]}

    def rejects(self, reason):
        with self.assertRaisesRegex((ValueError, AssertionError, RuntimeError, SystemExit), reason):
            audit.inventory(json.dumps(self.ledger).encode())

    def test_input(self):
        self.args[audit.NS + "incidence_trace_return"].append(["assumed", True, "And", []])
        self.rejects("Changed formal input")

    def test_model(self):
        self.args[audit.NS + "incidence_model"].append(["given", True, "And", []])
        self.rejects("Model must be closed")

    def test_hidden_line(self):
        self.data[audit.NS + "JoinedMode"][3].append(audit.NS + "Critical")
        self.rejects("Hidden selection|Wrong group")

    def test_selection_changed(self):
        self.data[audit.NS + "polar_select"][2] += " changed"
        self.rejects("Changed original selection")

    def test_hidden_adjoint(self):
        self.data[audit.NS + "PullsColumn"][3].append(audit.JOINT + "am_star")
        self.rejects("Adjoint assumed in column test")

    def test_recurrence_in_direct_proof(self):
        self.data[audit.NS + "incidence_line"][3].append(audit.NS + "NormStep")
        self.rejects("Circular dependency|Wrong group")


if __name__ == "__main__":
    unittest.main()
