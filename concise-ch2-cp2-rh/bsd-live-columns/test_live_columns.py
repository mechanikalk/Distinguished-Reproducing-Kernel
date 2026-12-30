"""Guard the assumptions and check the endpoint and support scopes."""
import gzip
import json
import unittest

import check_live_columns as audit
from check_live_columns import BRANCH, NS, points
import review_live_columns as report
from test_strides import Strides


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
                          if not name.startswith("bsd-live-columns/")}, audit.summary()["sources"])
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

    def test_inputs(self):
        common = "w hA hB mask nh path hr nr "
        for name, binders in {
            "bzf_cross": "w hA hB mask path hn nn cross hp pt",
            "bzf_moment": common+"hm nm hg ng hb",
            "bzf_classify": common+"first second sum",
            "bzf_rank": common+"hj hl sum",
            "bzf_obstruction": common+"hj hl sum",
            "bzf_covered": "w hA hB mask hp avoid cover hm mj jk kp",
            "bzf_window": "w hA hB mask hp avoid cover two hm nm im mj jk kp",
            "bzf_challenge": "w base",
            "bzf_core": "w", "bzf_joint": "w", "bzf_direct": "given", "bzf_return": "given",
        }.items():
            self.assertEqual([b[0] for b in self.args[NS+name] if b[1]], binders.split(), name)

    def test_presentation_covers_prime(self):
        self.data[NS+"BZfChallenge"][3].remove(NS+"BACovers")
        self.rejected("Missing statement component")

    def test_same_weight_restrictions(self):
        self.data[NS+"BZfWindow"][3].remove(NS+"BZcMoment")
        self.rejected("Missing statement component")

    def test_missing_nonzero(self):
        self.data[NS+"BZfSignal"][3].remove(audit.ROW)
        self.rejected("Missing statement component")

    def test_missing_observation(self):
        self.data[NS+"BZfMute"][3].remove(NS+"BZdCross")
        self.rejected("Missing statement component")

    def test_missing_intersection(self):
        self.data[NS+"bzf_union"][3].remove(NS+"byy_pair")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bzf_union"):
            audit.check_predecessors(self.data, {})

    def test_missing_walk(self):
        self.data[NS+"bzf_bound"][3].remove(NS+"bzf_walk")
        with self.assertRaisesRegex(ValueError, "Missing supplier for bzf_bound"):
            audit.check_predecessors(self.data, {})

    def test_rank_contamination(self):
        self.data[NS+"bzf_detect"][3].append(NS+"BUIndependent")
        self.rejected("Dependent measurements")

    def test_fading_contamination(self):
        self.data[NS+"bzf_moment"][3].append(NS+"BOFades")
        self.rejected("Dependent measurements")

    def test_conjunctions(self):
        _,_,sources = report.prior.inventory(audit.SAVED)
        hits = report.index({n:sources[n] for n in ("BDrRead","BZbJoint","BZfSeen","BZfMute")})
        self.assertIn("BDrRead",hits)
        self.assertIn("BZbJoint",hits)
        self.assertIn("BZfSeen",hits)
        report.prior.audit_scopes()


if __name__ == "__main__":
    unittest.main()
