"""Guard the assumptions and check the endpoint and support scopes."""
import gzip
import json
import unittest

from test_signed_totals import SignedTotals
import check_signed_support as audit
from check_signed_support import BRANCH, NS, points
import review_signed_support as report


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
                          if not name.startswith("bsd-signed-support/")}, audit.summary()["sources"])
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
        for key in ["bzd_cross", "bzd_square", "bzd_large", "bzd_pair", "bzd_length"]:
            self.assertFalse(routes[NS+key].keys() & {"BOThin","BOFades","BUIndependent"})
        for key in ["bzd_search", "bzd_large", "bzd_once", "bzd_length"]:
            scope = points.lock.closure(self.data, NS+key)
            self.assertFalse(scope & {NS+n for n in audit.NO_TEST})
        scope = points.lock.closure(self.data, audit.CORE_ENTRY)
        self.assertFalse(scope & {NS+n for n in audit.NO_RANK})
        self.assertIn(audit.CORE_ENTRY, points.lock.closure(self.data, audit.ENTRY))
        self.assertIn(NS+"bzd_joint", points.lock.closure(self.data, audit.ENTRY))

    def test_rank_inserted_in_search(self):
        self.data[NS+"bzd_search"][3].append(NS+"BUIndependent")
        self.rejected("Dependent measurements")

    def test_missing_signed_middle(self):
        self.data[NS+"BZdCross"][3].remove(NS+"BZdMiddle")
        self.rejected("Missing statement component")

    def test_omitted_square(self):
        self.data[NS+"BZdCells"][3].remove(NS+"BZdSquare")
        self.rejected("Missing statement component")

    def test_unlinked_exchange(self):
        self.data[NS+"bzd_loss"][3].remove(NS+"bzd_exchange")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bzd_loss"):
            audit.check_predecessors(self.data, {})

    def test_suppressed_sign(self):
        self.data[NS+"bzd_cross"][3].remove(NS+"bzb_sign")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bzd_cross"):
            audit.check_predecessors(self.data, {})

    def test_actual_parameters(self):
        for name, expected in {
            "bzd_first": "w data hn nn hj hd read jx",
            "bzd_cross": "w data one hm hn nn ne weight full",
            "bzd_square": "w data one fac hn hp hv fresh pv pa lost",
            "bzd_pair": "w data one fac marks",
            "bzd_test": "w hA hB mask path nh hk hr nr large",
            "bzd_joint": "w",
            "bzd_direct": "given",
            "bzd_return": "given",
        }.items():
            explicit = [b[0] for b in self.args[NS+name] if b[1]]
            self.assertEqual(explicit,expected.split(),name)

    def test_lower_bound_scope(self):
        report.prior.audit_scopes()
        def detects(s):
            return bool(report.index({"example":("test", "def Test : Prop := "+s)}))
        self.assertTrue(detects("CountPrime Q e o p → Within Q e o p n → R n"))
        self.assertTrue(detects("rc_count Q e o k → ¬ SameRow Q k o → IntrinsicSum Q k e n → R n"))
        self.assertFalse(detects("rc_count Q e o k → IntrinsicSum Q k e n → R n"))
        self.assertFalse(detects("CountPrime Q e o p ↔ Within Q e o p n"))
        self.assertFalse(detects("CountPrime Q e o p ∨ Within Q e o p n"))
        self.assertFalse(detects("(∀ p, CountPrime Q e o p) ∧ (∀ p, Within Q e o p n)"))
        self.assertFalse(detects("∀ p, CountPrime Q e o p → ∀ p, Within Q e o p n → R"))

    def test_conjunctions(self):
        _,_,sources = report.prior.inventory(audit.SAVED)
        names = report.index({n: sources[n] for n in ("BEnResult","BZbJoint","BDrRead")}, named=False)
        for name, prefix in (("BEnResult","q"), ("BDrRead","n"), ("BZbJoint","n"), ("BZbJoint","p")):
            self.assertTrue(any(k.startswith(prefix+"@") and any(tag == "BOTotal" for tag, _ in tags)
                                for k, tags in names[name]))
        groups = report.at_least_two(sources)
        self.assertIn(("BZcMoment","n","body"),groups["nonunit positive count"])
        self.assertIn(("bsr_match","t","if"),groups["positive predecessor"])
        self.assertTrue(any(n == "BYmMarks" and slot.startswith("r@")
                            for n,slot,_ in groups["at least two"]))
        for name, terms in {
            "BZdFirst": ("am_mul Q e o n t u", "am_mul Q e o j y l", "Within Q e o d l",
                         "∀ s v z b,", "Smaller Q e o s t", "am_mul Q e o n s v",
                         "am_mul Q e o j z b", "Smaller Q e o b d"),
            "BZdQuiet": ("∃ b,", "∀ n,", "BZcMoment Q e o m r n G", "¬ ∃",
                         "BZdCross", "Smaller Q e o v t", "CountLength Q e o t i", "Smaller Q e o k i"),
            "BZdSquare": ("am_mul Q e o p p b", "BKAt", "BFsInside Q e o v",
                          "am_mul Q e o a y s", "CountDvd Q e o b", "BFsInside Q e o u",
                          "IntrinsicSum Q s h z"),
            "BZdPair": ("BZdCross", "BZcChange", "IntrinsicSum Q z E x", "am_mul Q e o j E g",
                        "Smaller Q e o o g", "BZdCells Q e o A B n p v u",
                        "Within Q e o g l₂", "∀ q s,", "BZdCells Q e o A B n q v s", "Smaller Q e o l₁ g"),
            "BZdJoint": ("BORepeat Q e o (BUCoeff Q e o A B h) i G", "IntrinsicSum Q j l i",
                         "BUIndependent Q e o A B i ↔", "∀ T U I J,", "∃ r,",
                         "BZdCells", "BZdPair", "BZdLarge Q e o k r G",
                         "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZdQuiet Q e o k r G"),
        }.items():
            tail = sources[name][1]
            for term in terms:
                self.assertIn(term,tail,name)
                tail = tail.split(term,1)[1]


if __name__ == "__main__":
    unittest.main()
