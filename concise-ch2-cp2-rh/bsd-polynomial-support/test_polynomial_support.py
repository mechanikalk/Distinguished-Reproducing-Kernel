"""Guard the assumptions and check the endpoint and support scopes."""
import gzip
import json
import unittest

from test_polynomial_totals import PolynomialTotals
import check_polynomial_support as audit
from check_polynomial_support import BRANCH, NS, points
import review_polynomial_support as report


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.summary = json.loads((audit.SAVED / "summary.json").read_text())
        cls.paths = points.files(pkg=BRANCH)
        cls.kinds = points.declarations(cls.paths, BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_evidence(self):
        # Full recursive inventory runs in replay_checked.py and --inventory.
        self.assertEqual(audit.sha(self.raw), self.summary["kernel_sha256"])
        self.assertEqual(points.fingerprints(self.paths), self.summary["sources"])
        self.assertEqual(self.summary[audit.LEDGER_KEY], audit.BSD_LEDGER)
        self.assertEqual({p for p in self.paths if p.parent == audit.HERE},
                         set(audit.HERE.glob("*.lean")))
        self.assertEqual({name: digest for name, digest in self.summary["sources"].items()
                          if not name.startswith("bsd-polynomial-support/")}, audit.summary()["sources"])
        self.assertEqual({NS+info[0] for info in self.kernel[2]}, self.kinds.keys())
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        points.check_routes(self.data, scopes, BRANCH)
        points.lock.validate(self.data, self.args, [audit.ENTRY])
        self.assertEqual(self.kinds.keys() - scopes[audit.ENTRY], {audit.MODEL})
        self.assertEqual(len(self.args), self.summary["recorded_theorems"])
        self.assertEqual(len(scopes[audit.ENTRY] & self.args.keys()), self.summary["general_theorems"])
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_unchanged_input(self):
        points.lock.validate(self.data, self.args, [audit.CORE_ENTRY, audit.ENTRY])
        for key in (audit.CORE_ENTRY, audit.ENTRY):
            self.args[key].append(["extra", True, "Exists", ["Exists"]])
            with self.assertRaisesRegex(ValueError, "Changed input"):
                points.lock.validate(self.data, self.args, [key])
            self.args[key].pop()

    def test_no_rank_or_fading_premise(self):
        _,routes = report.prior.traces(self.data)
        for key in ["bzc_moment", "bzc_uniform", "bzc_compare", "bzc_failure", "bzc_edge"]:
            self.assertFalse(routes[NS+key].keys() & {"BOThin","BOFades","BUIndependent"})
        for key in ["bzc_uniform", "bzc_moment", "bzc_edge", "bzc_local"]:
            scope = points.lock.closure(self.data, NS+key)
            self.assertFalse(scope & {NS+n for n in audit.NO_TEST})
        scope = points.lock.closure(self.data, audit.CORE_ENTRY)
        self.assertFalse(scope & {NS+n for n in audit.NO_RANK})
        self.assertIn(audit.CORE_ENTRY, points.lock.closure(self.data, audit.ENTRY))
        self.assertIn(NS+"bzc_joint", points.lock.closure(self.data, audit.ENTRY))

    def test_rank_inserted_in_estimate(self):
        self.data[NS+"bzc_collect"][3].append(NS+"BUIndependent")
        self.rejected("Dependent measurements")

    def test_removed_support_bound(self):
        self.data[NS+"BZcUniform"][3].remove(audit.POWER)
        self.rejected("Missing statement component")

    def test_missing_middle_scan(self):
        self.data[NS+"BZcTest"][3].remove(NS+"BZcChange")
        self.rejected("Missing statement component")

    def test_omitted_induction(self):
        self.data[NS+"bzc_collect"][3].remove(NS+"count_prime_induction")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bzc_collect"):
            audit.check_predecessors(self.data, {})

    def test_suppressed_sign(self):
        self.data[NS+"bzc_edge"][3].remove(NS+"bzc_side")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bzc_edge"):
            audit.check_predecessors(self.data, {})

    def test_actual_parameters(self):
        for name, expected in {
            "bzc_local": "w out hn nn move obs",
            "bzc_collect": "w hA hB mask path nh hg ng",
            "bzc_uniform": "w hA hB mask path nh hg ng hk",
            "bzc_moment": "w hA hB mask path nh hr nr hm nm",
            "bzc_edge": "w data one marks",
            "bzc_joint": "w",
            "bzc_direct": "given",
            "bzc_return": "given",
        }.items():
            explicit = [b[0] for b in self.args[NS+name] if b[1]]
            self.assertEqual(explicit,expected.split(),name)

    def test_conjunctions(self):
        report.prior.audit_scopes()
        _,_,sources = report.prior.inventory(audit.SAVED)
        groups = report.at_least_two(sources)
        self.assertIn(("BZcMoment","n","body"),groups["nonunit positive count"])
        self.assertIn(("bsr_match","t","if"),groups["positive predecessor"])
        self.assertTrue(any(n == "BYmMarks" and slot.startswith("r@")
                            for n,slot,_ in groups["at least two"]))
        for name, terms in {
            "BZcMoment": ("BLWeight Q e o G n a", "BLWeight Q e o (BODiv Q e o G) n b",
                          "Within Q e o m a", "Within Q e o m b", "Within Q e o c v",
                          "Within Q e o d v", "IntrinsicSum Q b q a"),
            "BZcUniform": ("∃ b,", "∀ n t v x,", "rpow_at Q e o n k v", "Within Q e o t v"),
            "BZcTest": ("∃ b,", "∀ n,", "BZcMoment Q e o m r n G", "∃ t v z,",
                        "BFsInside Q e o t n", "BZcChange Q e o t n z H", "BEBox Q e o m e n z"),
            "BZcJoint": ("BORepeat Q e o (BUCoeff Q e o A B h) i G", "IntrinsicSum Q j l i",
                          "BUIndependent Q e o A B i ↔", "∀ T U I J,", "∃ r,",
                          "BZcUniform Q e o k r G", "BZcLate Q e o k r G",
                          "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G G"),
        }.items():
            tail = sources[name][1]
            for term in terms:
                self.assertIn(term,tail,name)
                tail = tail.split(term,1)[1]


if __name__ == "__main__":
    unittest.main()
