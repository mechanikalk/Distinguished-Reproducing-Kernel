"""Guard the assumptions and check the endpoint and support scopes."""
import gzip
import json
import unittest

import check_full_support as audit
from check_full_support import BRANCH, NS, points
import review_full_support as report
from test_full_totals import FullTotals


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
                          if not name.startswith("bsd-full-support/")}, audit.summary()["sources"])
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
        _, routes = report.prior.traces(self.data)
        for key in ["bze_power", "bze_all", "bze_uniform", "bze_large", "bze_pair", "bze_many"]:
            self.assertFalse(routes[NS+key].keys() & {"BOThin", "BOFades", "BUIndependent"})
        for key in ["bze_lift", "bze_power", "bze_uniform", "bze_large", "bze_many"]:
            scope = points.lock.closure(self.data, NS+key)
            self.assertFalse(scope & {NS+n for n in audit.NO_TEST})
        self.assertFalse(points.lock.closure(self.data, audit.CORE_ENTRY)
                         & {NS+n for n in audit.NO_RANK})
        scope = points.lock.closure(self.data, audit.ENTRY)
        self.assertTrue({NS+"bze_joint", audit.CORE_ENTRY} <= scope)

    def test_inserting_independence(self):
        self.data[NS+"bze_uniform"][3].append(NS+"BUIndependent")
        self.rejected("Dependent measurements")

    def test_reintroducing_omission(self):
        self.data[NS+"BZeUniform"][3].append(NS+"BSpRough")
        self.rejected("Dependent measurements")

    def test_missing_divisor(self):
        self.data[NS+"BZeMany"][3].remove(NS+"CountDvd")
        self.rejected("Missing statement component")

    def test_missing_all_prime_argument(self):
        self.data[NS+"bze_all"][3].remove(NS+"bze_walk")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bze_all"):
            audit.check_predecessors(self.data, {})

    def test_missing_pair(self):
        self.data[NS+"bze_joint"][3].remove(NS+"bze_marked")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bze_joint"):
            audit.check_predecessors(self.data, {})

    def test_actual_parameters(self):
        for name, expected in {
            "bze_all": "w hA hB mask nh path",
            "bze_power": "w data hs sj ee hb cost",
            "bze_large": "w hA hB mask nh path hk",
            "bze_uniform": "w hA hB mask nh path hk",
            "bze_pair": "w data one fac marks",
            "bze_test": "w hA hB mask nh path hr nr large",
            "bze_joint": "w",
            "bze_direct": "given",
            "bze_return": "given",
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

        self.assertTrue(detects("CountPrime Q e o p → SameRow Q q p → SameRow Q n q → R"))
        self.assertTrue(detects("CountPrime Q e o p → CountDvd Q e o p n → Smaller Q e o o n → R"))
        self.assertFalse(detects("CountPrime Q e o p → CountDvd Q e o p n → R"))
        self.assertTrue(detects("Smaller Q e o o x → Smaller Q e o o y → IntrinsicSum Q x y n → R"))
        self.assertFalse(detects("Smaller Q e o o x → IntrinsicSum Q x y n → R"))
        self.assertTrue(detects("BZcMoment Q e o m r n G → R"))
        self.assertFalse(detects("BZdCross Q e o n m c x j d t u y l G → R"))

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
            "BZeUniform": ("∀ m,", "∃ b,", "∀ n t v x,", "rpow_at Q e o n k v", "Within Q e o t v",
                           "BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x", "BEBox Q e o m e n x"),
            "BZeLarge": ("∀ m,", "∃ a,", "∀ n", "BZdCross Q e o n m c x j d t u y l G", "BZeMany"),
            "BZeQuiet": ("∃ b,", "∀ n,", "Within Q e o r n", "BZcMoment Q e o m r n G", "¬ ∃",
                         "BZdCross Q e o n m c x j d t u y l G", "BZeMany Q e o n k t"),
            "BZeMany": ("Smaller Q e o v t", "CountLength Q e o t i", "Smaller Q e o k i",
                        "∀ r,", "Within Q e o r n", "∃ a b g,", "am_mul Q e o a b t", "CountDvd Q e o b r",
                        "CountDvd Q e o p a ↔ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p r",
                        "Smaller Q e o v a", "CountLength Q e o a g", "Smaller Q e o k g"),
            "BZeJoint": ("BORepeat Q e o (BUCoeff Q e o A B h) i G", "∀ r k,",
                         "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZeQuiet Q e o k r G",
                         "IntrinsicSum Q j l i", "BUIndependent Q e o A B i ↔", "∀ T U I J,", "∃ g,",
                         "BZdCells", "BZePair", "BZeMarked"),
        }.items():
            source = sources[name][1]
            self.assertNotIn("BSpRough", source)
            start = 0
            for term in terms:
                self.assertIn(term, source[start:], name)
                start = source.index(term, start) + len(term)


if __name__ == "__main__":
    unittest.main()
