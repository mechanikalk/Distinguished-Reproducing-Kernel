"""Check paired cell losses, weighted scans, shared witnesses and proof dependencies."""
import gzip
import json
import unittest

from pathlib import Path
from types import SimpleNamespace
from runpy import run_path

readings = SimpleNamespace(**run_path(str(Path(__file__).resolve().parent.parent / "bsd-chord-return/readings.py")))

import check_paired_loss as audit
from check_paired_loss import BRANCH, NS, points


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
                          if not name.startswith("bsd-paired-loss/")}, audit.summary()["sources"])
        self.assertEqual({NS+info[0] for info in self.kernel[2]}, self.kinds.keys())
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        points.check_routes(self.data, scopes, BRANCH)
        points.lock.validate(self.data, self.args, [audit.ENTRY])
        self.assertEqual(self.kinds.keys() - scopes[audit.ENTRY], {audit.MODEL})
        self.assertEqual(len(self.args), self.summary["recorded_theorems"])
        self.assertEqual(len(scopes[audit.ENTRY] & self.args.keys()), self.summary["general_theorems"])
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_direct_input_and_dependencies(self):
        points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])
        deps = points.lock.closure(self.data, audit.CORE_ENTRY)
        aggregate = points.lock.closure(self.data, audit.ENTRY)
        self.assertLess(deps, aggregate)
        self.assertIn(points.lock.ANCHOR, deps)
        anchor = points.lock.closure(self.data, points.lock.ANCHOR)
        report = (audit.SAVED / "review.txt").read_text()
        added = report.split("including the direct theorem\n", 1)[1].splitlines()
        self.assertEqual(added, [self.data[n][1]+" "+n for n in sorted(deps-anchor)])
        for n in audit.ROUTES["byt_direct"]:
            self.assertIn(audit.qualified(n), deps)
        for n in ("byp_rank", "BYpSpan", "BYpQuiet", "byq_joint", "BOThin",
                  "BUIndependent", "BUBSD", "BOFades", "BYsCut", "BYtTogether", "BYtSmall"):
            self.assertIn(NS+n, aggregate)
            self.assertNotIn(NS+n, deps)
        self.args[audit.CORE_ENTRY].append(["premise", True, "Exists", ["Exists"]])
        with self.assertRaisesRegex(ValueError, "Changed input"):
            points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_measurements_do_not_use_the_conclusion(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, forbidden in audit.INDEPENDENT.items():
            for bad in forbidden:
                with self.subTest(name=name, bad=bad):
                    key = NS + name
                    dep = bad if "." in bad else NS + bad
                    self.assertNotIn(dep, scopes[key])
                    scopes[key].add(dep)
                    try:
                        with self.assertRaisesRegex(ValueError, "Dependent measurements in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        scopes[key].remove(dep)

    def test_missing_statement_components(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, parts in audit.STATEMENTS.items():
            row = self.data[NS + name]
            deps = row[3 if row[1] == "definition" else 4]
            for part in parts:
                with self.subTest(name=name, part=part):
                    idx = deps.index(part if "." in part else NS + part)
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing statement component in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        deps.insert(idx, removed)

    def test_direct_use(self):
        records = {row[0]: row for row in self.kernel[1]}
        for name, dependencies in audit.DIRECT.items():
            deps = self.data[NS + name][3]
            for dependency in dependencies:
                with self.subTest(name=name, dependency=dependency):
                    idx = deps.index(audit.qualified(dependency))
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing supplier for " + name):
                            audit.check_predecessors(self.data, records)
                    finally:
                        deps.insert(idx, removed)

    def test_preceding_result_removed(self):
        self.data[audit.ENTRY][3].remove(NS+"bys_core")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bkr_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bkr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_same_row_clauses(self):
        from review_paired_loss import same_row_mentions, target_references, measurements
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("BYpEmpty", groups[-2] - groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        self.assertIn("BYoJoint", {r[1] for r in refs["BYoFailure"]})
        self.assertIn("BYnJoint", {r[1] for r in refs["BYnMarked"]})
        self.assertNotIn("BOFades", measurements(self.data, NS+"BYnMarked"))
        self.assertNotIn("BUIndependent", measurements(self.data, NS+"BYnJoint"))

    def test_statement_boundary(self):
        from review_paired_loss import measurements
        direct = measurements(self.data, audit.CORE_ENTRY)
        self.assertLessEqual({"BYtCore", "BYtBound", "BYtWeight", "BYtCell",
                              "BUCoeff", "BUMask", "BSmSize", "BPgUnit"}, direct)
        self.assertFalse({"BOThin", "BOFades", "BUIndependent", "BUBSD", "BYtSmall"} & direct)
        together = measurements(self.data, NS+"BYtTogether")
        self.assertLessEqual({"BODiv", "BOTotal", "BLAt", "BYjRest", "BYtWeight", "BSmSize"}, together)
        self.assertFalse({"BOThin", "BOFades", "BYtSmall", "BUFree"} & together)
        small = measurements(self.data, NS+"BYtSmall")
        self.assertLessEqual({"BYjRest", "BLAt", "BEBox"}, small)
        self.assertFalse({"BOThin", "BOFades", "BUIndependent", "BUFree"} & small)
        self.assertLessEqual({"BOThin", "BYtTogether", "BYtSmall", "BYtWeight"},
                             measurements(self.data, NS+"byt_small"))
        gap = measurements(self.data, NS+"BYtGap")
        self.assertLessEqual({"BLAt", "BYjRest", "BYtWeight", "BEBox"}, gap)
        self.assertFalse({"BUFree", "BOFades", "BOThin", "BUIndependent"} & gap)
        self.assertIn("BYtJoint", measurements(self.data, audit.ENTRY))
        self.assertLessEqual({"BYtTogether", "BYtGap", "BYtSmall", "BUCoeff", "BUMask", "BOThin"},
                             measurements(self.data, NS+"BYtJoint"))
        # The previous direct wrapper is omitted. Check the same theorem
        # through the retained proof of the tangent result.
        statement = measurements(self.data, NS+"bys_core")
        for name in ("BUFree", "BUSpan", "BUClosed", "BULine", "BYsCut", "BYsNear", "BYsStep", "BYsCross"):
            self.assertIn(name, statement)
        proof = points.lock.closure(self.data, NS+"bys_core")
        for name in ("BYsArm", "BYsSmall", "BYsPair", "BYsEven"):
            self.assertIn(NS+name, proof)
            self.assertNotIn(name, statement)
        for name in ("BUCoeff", "BOThin", "BOFades", "BUBSD", "BUIndependent"):
            self.assertNotIn(NS+name, proof)
        change = measurements(self.data, NS+"BYrChange")
        self.assertTrue({"BUCoeff", "BOTotal", "BLRest", "BVLeft"} <= change)
        self.assertFalse({"BUFree", "BUChain", "BOFades"} & change)

    def test_one_mask_and_one_frequency(self):
        from review_paired_loss import bodies
        names = {"byt_saving", "byt_collect", "byt_position", "byt_fold"}
        terms = {name: " ".join(body.split()) for name, body in bodies(names, theorems=True).items()}
        for name in ("byt_saving", "byt_fold"):
            self.assertIn("BUMask Q e o A B h", terms[name])
            self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i G", terms[name])
            self.assertNotIn("BOThin", terms[name])
        saving = terms["byt_saving"]
        self.assertLess(saving.index("∃ k t"), saving.index("∀ a x y"))
        self.assertIn("BODiv Q e o (BPgUnit Q e o t) a x → BSmSize Q e o G a y", saving)
        self.assertIn("IntrinsicSum Q x e j → am_mul Q e o j y u → am_mul Q e o j u v", saving)
        collect = terms["byt_collect"]
        self.assertIn("BYtWeight Q e o t d W", collect)
        self.assertIn("BODiv Q e o (BPgUnit Q e o t) n x", collect)
        self.assertIn("BBFold Q e o G W n y", collect)
        self.assertIn("am_mul Q e o x y u", collect)
        self.assertIn("Within Q e o y l ∧ Within Q e o u l", collect)
        position = terms["byt_position"]
        self.assertIn("BPgPrime Q e o r p → BPgPrime Q e o t p ∧ ∃ v, BYtCell", position)
        self.assertIn("BYtWeight Q e o t d (BYtMark Q e o A B r F x y z)", position)
        mark = " ".join(bodies({"BYtMark"})["BYtMark"].split())
        self.assertIn("BFsKeep Q o (BPgPrime Q e o r) (fun p v => BYtCell Q e o A B p F x y z v)", mark)

    def test_uniform_cut_and_exact_readings(self):
        from review_paired_loss import bodies
        names = {"BYtCell", "BYtPair", "BYtBound", "BYtTogether", "BYtSmall"}
        terms = {name: " ".join(body.split()) for name, body in bodies(names).items()}
        cell = terms["BYtCell"]
        self.assertIn("BYoScan Q e o A B p F x y i d ∧ BYoScan Q e o A B p F x z j g", cell)
        self.assertIn("CountDivision Q e o p l b a ∧ CountDivision Q e o p m r a", cell)
        self.assertIn("IntrinsicSum Q i j s ∧ IntrinsicSum Q d g u ∧ IntrinsicSum Q u v s", cell)
        pair = terms["BYtPair"]
        self.assertIn("BPgPrime Q e o r p → BPgPrime Q e o t p", pair)
        self.assertIn("BYtCell Q e o A B p F x y z u ∧ BYtCell Q e o A B p F a b c v "
                      "∧ ¬ SameRow Q u v", pair)
        for candidate in ("x y z", "a b c"):
            self.assertIn(f"BYtWeight Q e o t d (BYtMark Q e o A B r F {candidate})", pair)
        bound = terms["BYtBound"]
        self.assertLess(bound.index("∃ b"), bound.index("∀ n"))
        self.assertLess(bound.index("∀ n"), bound.index("∀ W"))
        self.assertIn("BLAt Q e o (BSmSize Q e o G) W n", bound)
        both = terms["BYtTogether"]
        self.assertLess(both.index("∃ b"), both.index("∀ n F x v"))
        self.assertIn("BOTotal Q e o (BODiv Q e o G) n x", both)
        for name in ("BYtTogether", "BYtSmall"):
            self.assertIn("BLAt Q e o G (BYjRest Q e o n F) n) o n v", terms[name])
        self.assertIn("BLAt Q e o (BODiv Q e o G) F n) o n u", both)
        self.assertIn("BSmSize Q e o (BLAt Q e o (BODiv Q e o G) F n)) o n a", both)
        self.assertIn("BLAt Q e o (BSmSize Q e o (BODiv Q e o G)) F n) o n z", both)
        self.assertIn("Box Q e o u a ∧ Box Q e o a z ∧ BEBox Q e o j n n z", both)
        self.assertIn("am_mul Q e o n x y ∧ IntrinsicSum Q u v y", both)
        self.assertIn("BEBox Q e o j e n x → BEBox Q e o m n n v", both)
        self.assertIn("BEBox Q e o j n n v → BEBox Q e o m e n x", both)

    def test_quantifiers_and_shared_witnesses(self):
        from review_paired_loss import bodies
        terms = {name: " ".join(body.split()) for name, body in bodies(
            {"BYsCut", "BYsCore", "BYsJoint", "BYrChange", "BYrIncrement", "BYrMarks", "BYrTriple"}).items()}
        self.assertIn("∀ x, BUSpan Q e o A B C r x → ¬ C x →", terms["BYsCore"])
        self.assertIn("BUFree Q e o A B C r ↔ ¬ C r ∧ ∀ x", terms["BYsCore"])
        self.assertIn("∃ t, BULine Q e o A B x x t ∧ ¬ C t ∧ ¬ BUSpan Q e o A B C t x", terms["BYsCore"])
        self.assertIn("∀ t, BULine Q e o A B x x t → ¬ SameRow Q x t → BYsCut Q e o A B C x t", terms["BYsCore"])
        self.assertIn("BUSpan Q e o A B C r x ↔ BUSpan Q e o A B C t x ∨ BYsNear", terms["BYsCut"])
        self.assertEqual(terms["BYsCut"].count("BYsCross"), 2)
        self.assertIn("BUFree Q e o A B H x → IntrinsicSum Q y b o → BYrTriple Q e o A B x y b T U",
                      terms["BYrMarks"])
        for sign in ("b", "y"):
            self.assertIn("BCuSide Q e o A B x "+sign+" F a c", terms["BYrTriple"])
        joint = terms["BYsJoint"]
        self.assertLess(joint.index("∀ s C F G i n"), joint.index("∀ k x b"))
        self.assertLess(joint.index("∃ H m N l"), joint.index("BVOutside"))
        self.assertIn("BYrTriple Q e o A B x y b G H", joint)
        self.assertIn("(∀ a c, G a c → H a c)", joint)
        self.assertIn("IntrinsicSum Q n n l ∧ IntrinsicSum Q l n N", joint)
        self.assertIn("BYrChange Q e o A B h n l N G H", joint)
        self.assertIn("BYsCut Q e o A B C x t ∧ ∀ a c, G a c ↔ H a c ∧ BUSpan Q e o A B C t a", joint)
        self.assertIn("IntrinsicSum Q c n t ∧ IntrinsicSum Q d N t ∧ IntrinsicSum Q d l c",
                      terms["BYrChange"])
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i F → IntrinsicSum Q i e j → "
                      "BORepeat Q e o (BUCoeff Q e o A B h) j G", terms["BYrIncrement"])
        self.assertIn("IntrinsicSum Q v s u", terms["BYrIncrement"])
        self.assertIn("IntrinsicSum Q x t y ∧ IntrinsicSum Q u e y", terms["BYrIncrement"])

    def test_two_actual_extensions(self):
        from review_paired_loss import bodies, measurements
        body = {name: " ".join(text.split()) for name, text in bodies({"BYsTogether", "BYsCommon"}).items()}
        proof, common = body["BYsTogether"], body["BYsCommon"]
        self.assertIn("BULine Q e o A B x x t ∧ BYsCut Q e o A B C x t", proof)
        for point, ordinate, family in (("x", "b", "H"), ("t", "v", "I")):
            self.assertIn(f"BYrMarks Q e o A B k (BUSpan Q e o A B C {point}) "
                          f"(BVInsert Q F {point} {ordinate}) {family}", proof)
        self.assertIn("(∀ a c, G a c ↔ H a c ∧ I a c) ∧ BVOutside Q e o (BYsCommon Q e o A B h n l N G H I)", proof)
        self.assertIn("IntrinsicSum Q m e N ∧ IntrinsicSum Q j e N", proof)
        for row in "GHI":
            self.assertIn("CountRead Q e o (BVLeft Q e o A B p "+row+")", common)
        self.assertIn("SameRow Q d v ∧ BUCount Q e o A B p t", common)
        self.assertIn("IntrinsicSum Q d N t ∧ IntrinsicSum Q v N t", common)
        self.assertIn("BCuBalance Q e o A B h p t) ∧ BYrIncrement Q e o A B h p", common)
        self.assertFalse({"BUFree", "BOThin", "BOFades"} & measurements(self.data, NS+"BYsCommon"))

    def test_conjunction_guards(self):
        from review_paired_loss import restrictions, target_references
        inherited = {"BYoRun", "BYpJoint", "BYpSpan", "BYpQuiet", "BYqJoint",
                     "BYsCore", "BYsTogether", "BUStep", "BYtCore", "BYtPair",
                     "BYtBound", "BYtTogether", "BYtGap", "BYtJoint"}
        self.assertLessEqual(inherited, {name for name, _ in restrictions(self.data)})
        refs = dict(target_references(self.data))["BUBSD"]
        self.assertTrue(refs)
        for _, name, _, stmt in refs:
            self.assertEqual(stmt.count("BUBSD Q e o ↔"), stmt.count("BUBSD"), name)

    def test_zero_and_joint_premises(self):
        from review_paired_loss import initial_tests
        checked = {name: label for name, _, label, _ in initial_tests(self.data)}
        self.assertEqual(len(checked), 11)
        self.assertEqual(checked["BMvResult"], "equivalent joint test")
        self.assertEqual(checked["BMagResult"], "signed hypothesis, absolute failure")
        self.assertEqual(checked["bmv_meet"], checked["byk_trial"])
        self.data[NS+"byk_trial"][4].remove(NS+"BOFades")
        with self.assertRaisesRegex(ValueError, "Recheck the conjunction in byk_trial"):
            list(initial_tests(self.data))

    def test_advancement_conditions(self):
        from review_paired_loss import advancement, measurements
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        self.assertEqual({name for name, _, _ in advancement(scopes)},
                         {"bcn_sample", "bcn_marks", "bop_slice", "bsp_span"})


class PairedLoss(unittest.TestCase):
    """Finite readings use a single equation and its original coefficient throughout."""

    @classmethod
    def setUpClass(cls):
        cls.h = readings.curve["omitted"](*readings.MODEL)
        cls.rows = list(readings.curve["layers"](*readings.MODEL))
        cls.limit = len(cls.rows[0]) - 1
        cls.eligible = [p for p in readings.curve["PRIMES"] if cls.h % p]
        cls.factors = [[] for _ in range(cls.limit + 1)]
        for p in cls.eligible:
            for n in range(p, cls.limit + 1, p):
                cls.factors[n].append(p)

    def test_two_deletions_from_same_grid(self):
        a, b = readings.MODEL
        old, point, third = readings.CHOICES
        tangent = readings.tangent(a, point)
        reduce_pair = readings.cube["reduce_pair"]
        self.assertEqual(reduce_pair(tangent, 11), reduce_pair(old, 11))
        for p in (5, 7, 13, 17, 19, 29, 37):
            full = readings.cube["cells"](a, b, p)
            self.assertEqual(len(full) + 1 + self.rows[0][p], p + 1)
            remaining = full - {reduce_pair(old, p)}

            def readings_at(cells):
                positions = {1 + x + p*y for x, y in cells}
                row = [int(i in positions) for i in range(p*p+1)]
                return len(positions), sum(positions), readings.affine["total"](row)[-1]

            before = readings_at(remaining)
            observed = {}
            for candidate in (point, third, tangent):
                x, y = reduce_pair(candidate, p)
                self.assertNotEqual(y, 0)
                losses = []
                for sign in (y, p-y):
                    self.assertIn((x, sign), remaining)
                    after = readings_at(remaining - {(x, sign)})
                    count, index, area = (u-v for u, v in zip(before, after))
                    self.assertEqual((count, index), (1, 1 + x + p*sign))
                    self.assertEqual(index + area, p*p + 1)
                    losses.append((index, area))
                (i, d), (j, g) = losses
                self.assertNotEqual(i, j)
                self.assertEqual((j-d, i-g), (2*x+1, 2*x+1))
                weight = i + j - d - g
                self.assertEqual(weight, 4*x+2)
                self.assertLess(weight, 4*p)
                for column, value in observed.items():
                    self.assertEqual(x == column, weight == value)
                observed[x] = weight
                if candidate == point and p == 5:
                    self.assertEqual((i, j, d, g, weight), (24, 9, 2, 17, 14))

    def test_frequency_saving(self):
        # These constants are checked on this finite range only. The
        # prime-power test is independent of the subsequent product test.
        self.assertEqual(self.factors[25], [5])
        self.assertEqual(self.factors[175], [5, 7])
        self.assertEqual(self.factors[385], [5, 7, 11])
        for row, c, d in zip(self.rows, (1, 1, 1, 2, 4), (4, 2, 1, 1, 1), strict=True):
            for p in self.eligible:
                m = p
                while m <= self.limit:
                    self.assertLessEqual((d+1)*abs(row[m]), d*m)
                    m *= p
            k = (2*d+1)*(2*d)*c
            for n in range(1, self.limit+1):
                self.assertLessEqual(abs(row[n]), c*n)
                for t in (self.h, 5*self.h):
                    x = sum(t % p != 0 for p in self.factors[n])
                    j = 2*d + x
                    self.assertLessEqual(j*(j+1)*abs(row[n]), k*n)
                    self.assertLessEqual((x+1)**2*abs(row[n]), k*n)

    def weights(self, extra=1, choice=1):
        # Both signs of each candidate are compared with the same older mark.
        # The added exclusion changes only the weights.
        x, _ = readings.CHOICES[choice]
        weights = [0]*(self.limit+1)
        for p in self.eligible:
            if extra % p:
                weights[p] = 4*(x % p)+2
        return weights

    def test_two_positions_on_the_same_row(self):
        # The two abscissas differ by one. Their paired weights therefore
        # differ by four at every eligible prime in this example.
        first = self.weights()
        second = self.weights(choice=2)
        for p in self.eligible:
            self.assertEqual(second[p]-first[p], 4)
        left, right = map(readings.affine["divisors"], (first, second))
        for d in range(1, self.limit+1):
            self.assertEqual(right[d]-left[d], 4*len(self.factors[d]))
        total, spaced = readings.affine["total"], readings.affine["spaced"]
        for row, successor in zip(self.rows, self.rows[1:]):
            before, after = total(row), total(successor)
            for n in (5, 25, 35, 175, 385, 1000):
                change = sum((right[d]-left[d])*spaced(before, d, n) for d in range(1, n+1))
                self.assertEqual(change, 4*sum(spaced(after, p, n) for p in self.eligible if p <= n))

    def test_uniform_gap_on_point_and_tangent(self):
        x = readings.CHOICES[1]
        a = readings.tangent(readings.MODEL[0], x)
        old = readings.CHOICES[0]
        position = readings.cube["reduce_pair"]
        primes = []
        for p in self.eligible:
            if a[0].denominator % p == 0 or a[1].denominator % p == 0:
                continue
            u, v = position(x, p), position(a, p)
            if u[1] and v[1] and len({u[0], v[0], position(old, p)[0]}) == 3:
                primes.append(p)
        self.assertIn(17, primes)
        self.assertNotIn(11, primes)
        total, spaced = readings.affine["total"], readings.affine["spaced"]
        for row, successor in zip(self.rows, self.rows[1:]):
            before, after = total(row), total(successor)
            mass = total(list(map(abs, successor)))
            for n in (17, 30, 55, 100, 200, 500, 1000):
                outcomes = []
                for point in (x, a):
                    mark = [0]*(self.limit+1)
                    for p in primes:
                        mark[p] = 4*position(point, p)[0]+2
                    charged = readings.affine["divisors"](mark)
                    u = sum(mark[p]*spaced(after, p, n) for p in primes if p <= n)
                    z = sum(mark[p]*spaced(mass, p, n) for p in primes if p <= n)
                    v = sum((n-charged[i])*spaced(before, i, n) for i in range(1, n+1))
                    self.assertEqual(u+v, n*after[n])
                    self.assertLessEqual(abs(u), z)
                    outcomes.append((u, v, z))
                (u, v, z), (s, r, t) = outcomes
                self.assertEqual(r-v, u-s)
                self.assertLessEqual(abs(r-v), z+t)
                for m in (1, 2, 4):
                    if 2*m*max(z, t) <= n**3:
                        self.assertLessEqual(m*abs(r-v), n**3)

    def test_collect_at_zero_and_repeated_factors(self):
        self.assertEqual(self.h, 10581504)
        self.assertEqual(self.factors[83], [])
        for weights in (self.weights(), self.weights(5), [4*i if i in self.eligible else 0
                                                         for i in range(self.limit+1)]):
            for row, k in zip(self.rows, (6, 4, 2, 2, 5), strict=True):
                # Check the finite premise before testing the loss of one
                # incidence and the common bound on the weighted fold.
                for n in range(1, self.limit+1):
                    x = len(self.factors[n])
                    self.assertLessEqual((x+1)**2*abs(row[n]), k*n)
                fold = readings.affine["convolution"](weights, list(map(abs, row)))
                for n in range(1, self.limit+1):
                    x = len(self.factors[n])
                    terms = []
                    for p in self.factors[n]:
                        a = n//p
                        self.assertEqual(x, len(self.factors[a]) + int(a % p != 0))
                        term = weights[p]*abs(row[a])
                        self.assertLessEqual(x*x*term, 4*k*n)
                        terms.append(term)
                    self.assertEqual(fold[n], sum(terms))
                    self.assertLessEqual(max(1, x)*fold[n], 4*k*n)
                    if x == 0:
                        self.assertEqual(fold[n], 0)

    def test_linear_scale_identity(self):
        total = readings.affine["total"]
        spaced = readings.affine["spaced"]
        comparisons = set()
        for depth, (row, successor) in enumerate(zip(self.rows, self.rows[1:])):
            self.assertEqual(readings.affine["divisors"](row), list(successor))
            before, after = total(row), total(successor)
            mass = total(list(map(abs, successor)))
            original = {}
            for extra in (1, 5):
                weights = self.weights(extra)
                charged = readings.affine["divisors"](weights)
                self.assertEqual(charged[175], weights[5] + weights[7])
                folded = total(readings.affine["convolution"](weights, list(map(abs, successor))))
                for n in (1, 5, 25, 35, 100, 175, 245, 385, 1000):
                    terms = [weights[p]*spaced(after, p, n) for p in self.eligible if p <= n]
                    u, a = sum(terms), sum(map(abs, terms))
                    z = sum(weights[p]*spaced(mass, p, n) for p in self.eligible if p <= n)
                    v = sum((n-charged[d])*spaced(before, d, n) for d in range(1, n+1))
                    self.assertEqual(z, folded[n])
                    self.assertLessEqual(abs(u), a)
                    self.assertLessEqual(a, z)
                    self.assertEqual(u+v, n*after[n])
                    if extra == 1:
                        original[n] = (u, v)
                    else:
                        previous, rest = original[n]
                        self.assertEqual(previous-u, 14*spaced(after, 5, n))
                        self.assertEqual(v-rest, previous-u)
                        if n == 5:
                            self.assertNotEqual(previous+v, n*after[n])
                    if (depth, extra, n) == (0, 1, 100):
                        self.assertEqual((after[n], u, a, z, v),
                                         (-2168, 185840, 203644, 282428, -402640))
                    for m in (1, 2, 3, 8):
                        if 2*m*z <= n**3 and u:
                            if 2*m*abs(after[n]) <= n*n:
                                comparisons.add("total")
                                self.assertLessEqual(m*abs(v), n**3)
                            if 2*m*abs(v) <= n**3:
                                comparisons.add("remainder")
                                self.assertLessEqual(m*abs(after[n]), n*n)
        self.assertEqual(comparisons, {"total", "remainder"})


class Finite(unittest.TestCase):
    def test_tangent_intersection_and_common_counts(self):
        # The exact intersection is on rational pairs. Separate injectivity
        # at a prime does not exclude collisions between the two extensions.
        a, b = readings.MODEL
        old = readings.CHOICES[:1]
        x = readings.CHOICES[1]
        t = readings.tangent(a, x)
        self.assertEqual((64*t[0], 512*t[1]), (281, 4093))
        left, right = old+(x,), old+(t,)
        def marks(choices):
            return set(list(readings.stages(choices))[-1])
        H, I = marks(left), marks(right)
        self.assertEqual(H & I, marks(old))
        self.assertEqual((len(H), len(I), len(H & I)), (8, 8, 2))
        for p, size in ((17, 2), (37, 4)):
            def reduced(points):
                return {readings.cube["reduce_pair"](point, p) for point in points}
            self.assertEqual(len(reduced(H) & reduced(I)), size)
            one = readings.at_prime(a, b, left, p)
            two = readings.at_prime(a, b, right, p)
            self.assertEqual(one, two)
            self.assertEqual(one[1][2]-one[2][2], 6)
            if p == 17:
                self.assertEqual(one[1][-2:], (-62, 1012))
                self.assertEqual(one[2][-2:], (137, 814))

    def test_symmetric_and_nested(self):
        a, b = readings.MODEL
        before = set()
        for depth, marks in enumerate(readings.stages(readings.CHOICES)):
            self.assertEqual(len(marks), 3**depth-1)
            self.assertEqual(len(set(marks)), len(marks))
            self.assertLessEqual(before, set(marks))
            for x, y in marks:
                self.assertNotEqual(y, 0)
                self.assertIn((x, -y), marks)
                self.assertEqual(y*y, x**3+a*x+b)
            before = set(marks)

    def test_returns_from_an_earlier_example(self):
        original = readings.RETURN
        self.assertEqual(readings.tangent(-7, original[-1]), original[0])
        self.assertEqual(len(set(list(readings.cube["cube"](original))[-1])), 7)
        marks = list(readings.stages(original))[-1]
        self.assertEqual((len(marks), len(set(marks))), (26, 20))
        with self.assertRaisesRegex(ValueError, "repeated marks"):
            readings.at_prime(*readings.MODEL, original, 37)

    def test_grid_and_signed_change(self):
        a, b = readings.MODEL
        for prime in (37, 59, 61, 67, 71, 73, 79, 97, 103, 107, 109, 113, 127):
            rows = readings.at_prime(a, b, readings.CHOICES, prime)
            if prime == 37:
                self.assertEqual([row[-2] for row in rows], [-360, -459, 274, 2402])
            N = readings.curve["count"](a, b, prime)
            J = prime*(prime+1)*(prime+2)//6
            for depth, marks, c, f, total, rest in rows:
                self.assertEqual(c + 3**depth, N)
                self.assertEqual(f + N, prime + 1 + depth)
                self.assertEqual(total + rest + N, J + depth + 1)
                if depth:
                    previous = rows[depth-1]
                    self.assertEqual(previous[2]-c, 2*3**(depth-1))
                    self.assertEqual(total + rest - sum(previous[-2:]), 1)

    def test_size_does_not_force_independence(self):
        # Both later points are in the line closure of the first.
        first = (1, 2)
        second = readings.old_position(-7, first)
        third = readings.old_position(-7, second)
        self.assertEqual(second, (9, -26))
        dependent = first, second, third
        self.assertEqual(len(set(list(readings.stages(dependent))[-1])), 26)
        first_list = set(list(readings.stages(dependent))[-1])
        other_list = set(list(readings.stages(readings.CHOICES))[-1])
        reduce_pair = readings.cube["reduce_pair"]
        self.assertNotEqual({reduce_pair(p, 37) for p in first_list},
                            {reduce_pair(p, 37) for p in other_list})
        self.assertEqual(readings.at_prime(*readings.MODEL, dependent, 37),
                         readings.at_prime(*readings.MODEL, readings.CHOICES, 37))

    def test_zero_and_nonempty_family(self):
        self.assertEqual(len(set(list(readings.stages(((-2, 0),)))[-1])), 1)
        # The tangent has old abscissa 3, with the other sign.
        points = ((3, -5), (-1, 1))
        self.assertEqual(readings.tangent(-1, points[-1]), (3, 5))
        self.assertEqual(len(set(list(readings.stages(points))[-1])), 6)


if __name__ == "__main__":
    unittest.main()
