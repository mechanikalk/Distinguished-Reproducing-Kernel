"""Test moving prime supports, signed deletions and the locked proof inputs."""
import gzip
import json
import unittest

from test_support_totals import CURVE, END, PRIMES, MovingTotals, keep, layers, spaced, total

import check_moving_support as audit
from check_moving_support import BRANCH, NS, points
from test_four_grids import Grids
from test_residues import Residues
from test_totals import Totals
from test_cross_difference_examples import Examples


class LeastSupports(unittest.TestCase):
    def failure(self, curve, i, h, m, n, t):
        row = layers(curve)[i]
        self.assertGreater(m*abs(total(row)[n]), n*n)
        # Search ALL earlier multipliers, including those incomparable by divisibility.
        for s in range(1, t):
            self.assertLessEqual(m*abs(total(keep(h*s, row))[n]), n*n, (curve, i, h, m, n, s))
        part = keep(h*t, row)
        x = total(part)[n]
        k = m if x > 0 else -m
        self.assertGreater(k*x, n*n)
        losses = {}
        residual = t
        for p in PRIMES:
            if t % p:
                continue
            self.assertLessEqual(p, n)
            self.assertTrue(h % p and (t//p) % p)
            residual //= p
            y = total(keep(h*(t//p), row))[n]
            z = sum((n+1-j)*part[j] for j in range(p, n+1, p))
            self.assertEqual(x, y+z)
            self.assertLessEqual(m*abs(y), n*n)
            self.assertGreater(k*z, 0)
            stride = sum((n+1-p*j)*part[j] for j in range(1, n//p+1))
            if n < p*p:
                self.assertEqual(row[p]*stride, z)
            losses[p] = z, stride
        self.assertEqual(residual, 1)
        return x, losses

    def test_three_new_primes(self):
        self.assertEqual(self.failure(CURVE, 0, 1, 5, 14, 455),
                         (-48, {5: (-20, 10), 7: (-32, 8), 13: (-10, 2)}))
        # At depth one the original mask still excludes two and three.
        # Each appears in the first failure through the divisor pass.
        self.assertEqual(self.failure(CURVE, 1, 35, 5, 13, 66),
                         (42, {2: (34, 34), 3: (26, 26), 11: (9, 3)}))
        self.assertEqual(self.failure(CURVE, 2, 5, 2, 194, 66),
                         (30847, {2: (25545, 17567), 3: (20526, 12318), 11: (12048, 3308)}))

    def test_overlap_in_both_losses(self):
        x, losses = self.failure(CURVE, 0, 1, 9, 35, 35)
        self.assertEqual((x, losses), (-146, {5: (-65, 5), 7: (-108, 27)}))
        row = layers(CURVE)[0]
        self.assertEqual(row[35], 8)
        self.assertEqual(x, 35+losses[5][0]+losses[7][0]-row[35])
        self.assertNotEqual(row[5]*losses[5][1], losses[5][0])  # 5² is already visible.
        self.assertEqual(row[7]*losses[7][1], losses[7][0])

    def test_orientation_comes_from_restricted_sum(self):
        row = layers((2, -1))[0]
        x, losses = self.failure((2, -1), 0, 5, 18, 258, 119)
        self.assertEqual((total(row)[258], x), (-9624, 3702))
        self.assertEqual(losses, {7: (3836, -1736), 17: (2112, -352)})
        self.assertEqual(row[17], -6)
        self.assertEqual(row[17]*losses[17][1], 2112)
        self.assertLess(258, 17**2)

    def test_same_prime_after_marks(self):
        marks = ((0, 1), (1, 1), (-1, 1), (0, -1))
        for p in PRIMES[2:14]:
            if p == 23:
                continue
            grid = {(x, y) for x in range(p) for y in range(p) if (x*x*x-x+1-y*y) % p == 0}
            for k, row in enumerate(layers(CURVE)):
                marked = {(x % p, y % p) for x, y in marks[:k]}
                surviving = len(grid-marked)
                self.assertEqual(len(grid)-surviving, k)
                self.assertEqual(surviving+row[p], p)
                part = keep(35*p, row)
                n = min(END, p*p-1)
                stride = sum((n+1-p*j)*part[j] for j in range(1, n//p+1))
                lost = sum((n+1-j)*part[j] for j in range(p, n+1, p))
                self.assertEqual((p-surviving)*stride, lost)

    def test_stride_before_square(self):
        for curve in (CURVE, (2, -1)):
            for i, row in enumerate(layers(curve)):
                for p in PRIMES[:14]:
                    for h in (1, 5, 35, 115):
                        part = keep(h*p, row)
                        lost = total(x if j % p == 0 else 0 for j, x in enumerate(part))
                        stride = tuple(spaced(total(part), p))
                        for n in range(min(END+1, p*p)):
                            self.assertEqual(lost[n], row[p]*stride[n], (curve, i, p, h, n))


class Nonunit(unittest.TestCase):
    """Compute each of the three parts separately before comparing them."""

    @staticmethod
    def weights(row):
        result = [0]*(END+1)
        for n in range(1,END+1):
            result[n] = n-sum(result[d]*row[n//d] for d in range(1,n) if n%d == 0)
        return result

    @classmethod
    def parts(cls, curve):
        for row in layers(curve):
            w = cls.weights(row)
            sums = total(row)
            middle = [0]*(END+1)
            # d=1 is the full total. d=n is the last weight.
            for d in range(2,END):
                for j in range(1,END//d+1):
                    term = w[d]*row[j]
                    for n in range(max(d+1,d*j),END+1):
                        middle[n] += (n+1-d*j)*term
            yield sums, middle, w

    def test_adjacent_weights_and_signed_totals(self):
        index = total(range(END+1))
        for curve in (CURVE, (2,-1)):
            parts = list(self.parts(curve))
            for i,(t,s,w) in enumerate(parts):
                for n in range(2,END+1):
                    self.assertEqual(t[n]+s[n]+w[n], index[n])
                    if not i:
                        continue
                    prior, before, old = parts[i-1]
                    q = sum(w[d] for d in range(1,n) if n%d == 0)
                    self.assertEqual(old[n]-w[n], q)
                    self.assertEqual(t[n]+s[n]-prior[n]-before[n], q)
                    if n in PRIMES:
                        self.assertEqual(q, 1)
                    if all(w[d] >= 6 for d in range(2,n) if n%d == 0) and n not in PRIMES:
                        self.assertGreaterEqual(q, 7)

    def test_same_nonunit_different_increments(self):
        (t,s,w),(u,b,v),*_ = self.parts(CURVE)
        n = 35
        self.assertEqual((w[n],v[n],v[1]+v[5]+v[7]), (77,60,17))
        self.assertEqual((u[n]-t[n],b[n]-s[n]), (241,-224))
        self.assertEqual(u[n]+b[n]-t[n]-s[n],17)
        a,b = (total(keep(n,row))[n] for row in layers(CURVE)[:2])
        self.assertEqual((a,b,b-a),(-146,-102,44))

    def test_joint_restrictions_at_one_endpoint(self):
        # A pointwise implication cannot give the eventual estimate.
        t,s,w = next(self.parts(CURVE))
        index = total(range(END+1))
        k,n = 10,67
        self.assertEqual((w[n], t[n], index[n]-s[n]), (53,-534,-481))
        self.assertLessEqual(k,w[n])
        self.assertLessEqual(k*w[n],n*n)
        self.assertLessEqual(k+t[n]+s[n],index[n])
        self.assertGreater(k*abs(index[n]-s[n]),n*n)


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
                          if not name.startswith("bsd-moving-support/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["bzb_direct"]:
            self.assertIn(audit.qualified(n), deps)
        for n in ("bza_pick", "bza_uniform", "BZaOne", "BZaAll", "BZaMarks", "BZaJoint", "bza_meet",
                  "BZaLast", "BZaEdge", "bza_locked", "bza_edge",
                  "byz_pick", "byz_uniform", "BYzOne", "BYzAll", "BYzMarks", "BYzJoint", "byz_meet",
                  "byy_rank", "byy_together", "BUIndependent", "BUBSD",
                  "BZbSome", "BZbEvery", "bzb_outside", "BZbMarks", "bzb_together"):
            self.assertIn(NS+n, aggregate)
            self.assertNotIn(NS+n, deps)
        self.args[audit.CORE_ENTRY].append(["premise", True, "Exists", ["Exists"]])
        with self.assertRaisesRegex(ValueError, "Changed input"):
            points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])

    def test_no_independence_in_nonunit_estimates(self):
        for name in ("bzb_rate", "bzb_growth", "bzb_nonunit", "bzb_jump", "bzb_jump_low"):
            graph = points.lock.closure(self.data, NS+name)
            for forbidden in ("BUIndependent","BUFree","BUAdvance","bb_layer","bb_growth",
                              "bb_marks","BOFades","BOThin","BUStep","BUBSD"):
                self.assertNotIn(NS+forbidden,graph)
        self.assertIn(NS+"bl_cut",points.lock.closure(self.data, NS+"bzb_jump"))
        self.assertIn(NS+"bcv_class",points.lock.closure(self.data, NS+"bzb_window"))

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_missing_route_supplier(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, required in audit.ROUTES.items():
            for supplier in required:
                with self.subTest(name=name, supplier=supplier):
                    scope, dep = scopes[NS+name], audit.qualified(supplier)
                    scope.remove(dep)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing supplier for " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        scope.add(dep)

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
        self.data[audit.ENTRY][3].remove(NS+"bza_core")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.assertNotIn(audit.supplier.CORE_ENTRY, self.data)
        self.data.pop(NS+"bkr_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bkr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_conjunctions(self):
        from review_moving_support import same_row_mentions, target_references, REDUCTIONS, reduction_context
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("BYpEmpty", groups[-2] - groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        self.assertIn("byy_together", groups[-2] - groups[-1])
        self.assertNotIn("byy_rank", groups[-2])
        self.assertTrue({"byz_meet", "BYzJoint"} <= groups[-2] - groups[-1])
        self.assertNotIn("byz_tests", groups[-2])
        self.assertTrue({"bza_meet", "bza_locked", "BZaJoint"} <= groups[-2] - groups[-1])
        self.assertTrue({"bza_uniform", "bza_pick"} <= groups[1])
        self.assertNotIn("bza_tests", groups[-2])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        for _, name, _, text in refs["BUBSD"]:
            with self.subTest(name=name):
                self.assertEqual(text.count("BUBSD"), text.count("BUBSD Q e o ↔"))
        for target in REDUCTIONS:
            seen = {reduction_context(target, text) for _, _, _, text in refs[target]}
            self.assertEqual(seen, {"BUBSD", "BUClaim"}, target)
            self.assertEqual(reduction_context(target, "∀ A B h, " + target + " Q e o A B h"), "inspect")
        self.assertIn("BYuMeet", {entry[1] for entry in refs["BQtFace"]})
        self.assertIn("BYuRank", {entry[1] for entry in refs["BXqSupply"]})
        self.assertIn("byu_meet", {entry[1] for entry in refs["BYuMeet"]})
        for target, source in (("BYzEqual", "BYzCore"), ("BYzTrace", "byz_prime"),
                               ("BMvPick", "BYzOne"), ("BYzOne", "byz_tests"),
                               ("BYzAll", "byz_tests"), ("BYzMarks", "byz_meet"),
                               ("BYyChecks", "byz_meet"), ("BYzJoint", "BYzResult"),
                               ("BZaEval", "BZaCell"), ("BZaSign", "BZaCell"),
                               ("BZaCell", "BZaTrace"), ("BZaTrace", "BZaPower"),
                               ("BZaFour", "bza_unpaired"), ("BZaPair", "bza_unpaired"),
                               ("BZaFourth", "bza_four"), ("BZaOrbit", "bza_orbit"),
                               ("BZaLast", "BZaEdge"), ("BZaEdge", "bza_locked"),
                               ("BZaEdge", "bza_edge"), ("BMvPick", "BZaOne"), ("BZaOne", "bza_tests"),
                               ("BZaAll", "bza_tests"), ("BZaMarks", "bza_meet"),
                               ("BYyChecks", "bza_meet"), ("BZaJoint", "BZaResult"),
                               ("BZbBand", "BZbAt"), ("BZbStep", "bzb_diff"),
                               ("BZbAt", "BZbUniform"), ("BZbFixed", "bzb_fixed"),
                               ("BZbUniform", "bzb_failure"), ("BZbLeast", "BZbFailure"),
                               ("BZbLoss", "BZbFailure"), ("BZbSplit", "bzb_split"),
                               ("BZbFailure", "bzb_failure"), ("BZbSome", "bzb_outside"),
                               ("BZbEvery", "bzb_outside"), ("BFsKeep", "BZbStride"),
                               ("BFsInside", "BZbAt"), ("BZbFailure", "BZbLate"),
                               ("BZbLate", "BZbCore"), ("BZbStride", "BZbCore"),
                               ("BYyHit", "bzb_cells"), ("BZbMarks", "bzb_together"),
                               ("BZbLate", "bzb_together")):
            with self.subTest(target=target, source=source):
                self.assertIn(source, {entry[1] for entry in refs[target]})

    def test_generated_match_has_one_owner(self):
        from review_moving_support import generated_references
        helper = NS+"bsz_down.match_1"
        self.assertEqual(generated_references(self.data, "BInPass"), {helper: NS+"bsz_down"})
        self.data[NS+"byv_three"][3].append(helper)
        with self.assertRaisesRegex(ValueError, "Changed BInPass match helper or owner"):
            generated_references(self.data, "BInPass")

    def test_same_prime_and_order(self):
        from review_moving_support import bodies, check_order, restrictions
        clauses = restrictions()
        terms = bodies(set(clauses))
        for name, required in clauses.items():
            check_order(name, terms[name], required)
        for name, original, changed in (
            ("BOThin", "∀ x u y z,", "∃ x u y z,"),
            ("BOFades", "BOThin Q e o G", "BOThin Q e o F"),
            ("BUReading", "G p v", "G q v"),
            ("BQtFace", "BUFree Q e o A B C a", "BUFree Q e o A B C x"),
            ("BQtFace", "BVPick Q e o A B j", "BVPick Q e o A B i"),
            ("BYxMeet", "G N v k) z", "G N u k) z"),
            ("BYxMeet", "BZkRead Q e o r H", "BZkRead Q e o r C"),
            ("BYxClear", "G a N v k", "G a N v m"),
            ("BYxUniform", "∃ b,", "∀ b,"),
            ("BYxExact", "am_mul Q e o p u δ", "am_mul Q e o r u δ"),
            ("BYxCore", "∀ x, BUSpan", "∃ x, BUSpan"),
            ("BYxCore", "∀ x, U x → ¬ T x", "∀ x, U x → T x"),
            ("BYxCore", "∀ t, C t ↔ BUSpan", "∀ t, C t → BUSpan"),
            ("BYxJoint", "G) t H", "G) s H"),
            ("BYxJoint", "BUIndependent Q e o A B k", "BUIndependent Q e o A B i"),
            ("BYxJoint", "A B h) i ↔", "A B h) k ↔"),
            ("BYxJoint", "C H r p b", "C H r p p"),
            ("BYxJoint", "BYxClear Q e o A B i G", "BYxClear Q e o A B i F"),
            ("BMvPair", "a o) G n u", "a o) G n v"),
            ("BYdFlat", "¬ BUFree", "BUFree"),
            ("BYdRecover", "A B h) j G", "A B h) i G"),
            ("BYyHit", "G p b", "G n b"),
            ("BYyHit", "p k F G", "p k F H"),
            ("BYyHit", "b k a", "a k b"),
            ("BYyFit", "p h", "p g"),
            ("BYySub", "I a b →", "F a b →"),
            ("BYyChecks", "∀ T U I J,", "∃ T U I J,"),
            ("BYyChecks", "I x y ∨ J x y", "I x y ∧ J x y"),
            ("BYyChange", "G n u", "G n v"),
            ("BYyCopies", "G n p y", "H n p y"),
            ("BYyCopies", "q y δ", "k y δ"),
            ("BYySmall", "n n z", "n m z"),
            ("BYyBounded", "∃ b c,", "∀ b c,"),
            ("BYyFour", "F G H n b", "F G H n a"),
            ("BYyFour", "Q a t", "Q a d"),
            ("BYyCore", "A B h) k G", "A B h) i G"),
            ("BYyJoint", "k F G H j", "k F G H i"),
            ("BYyJoint", "A B g) k H", "A B h) k H"),
            ("BYyJoint", "A B k ∧ BOFades", "A B k ↔ BOFades"),
            ("BYyJoint", "∨ J x y) G", "∨ J x y) H"),
            ("BYyJoint", "G H p δ", "G H n δ"),
        ):
            with self.subTest(name=name, change=changed):
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, terms[name].replace(original, changed), clauses[name])

    def test_complete_scans_and_shared_cutoffs(self):
        from review_moving_support import bodies, check_order, restrictions
        clauses = restrictions()
        edits = (
            ("BYzSum", "x e i", "x e p"),
            ("BYzSum", ") o p s", ") e p s"),
            ("BYzRoot", "Q a B t", "Q a a t"),
            ("BYzRoot", "C p v j", "C p j v"),
            ("BYzCubic", "A x s", "A a s"),
            ("BYzCol", "p a B v", "p a A v"),
            ("BYzProd", "G x b", "G z b"),
            ("BYzTrace", "A p B) c", "A p A) c"),
            ("BYzTrace", "c s p", "c p s"),
            ("BYzEqual", "A y b", "A x b"),
            ("BYzEqual", "v e", "v o"),
            ("BYzCore", "¬ CountDvd Q e o p u", "CountDvd Q e o p u"),
            ("BYzCore", "p d b", "p d s"),
            ("BYzCore", "p d s", "p b s"),
            ("BYzCore", "A p B a", "A p B b"),
            ("BYzCore", "G p v", "G p a"),
            ("BYzCore", "o B h p a", "A B h p a"),
            ("BYzCore", "l p m", "k p m"),
            ("BMvPick", "p t", "p h"),
            ("BMvPick", "p b c", "p k c"),
            ("BMvPick", "B g) i H", "B h) i H"),
            ("BYzOne", "∀ t,", "∃ t,"),
            ("BYzOne", "∃ N,", "∀ N,"),
            ("BYzOne", "i t e k n", "i t k k n"),
            ("BYzAll", "∃ N,", "∀ N,"),
            ("BYzAll", "∀ p g H x,", "∃ p g H x,"),
            ("BYzAll", "p h g", "p g h"),
            ("BYzAll", "B g) i H", "B h) i H"),
            ("BYzAll", "H n x", "H p x"),
            ("BYzMarks", "∃ b,", "∀ b,"),
            ("BYzMarks", "i j k", "i j m"),
            ("BYzMarks", "∀ F R,", "∃ F R,"),
            ("BYzMarks", "∀ p,", "∃ p,"),
            ("BYzMarks", "F x y ∨ R x y", "F x y ∧ R x y"),
            ("BYzMarks", "G n a", "G p a"),
            ("BYzMarks", "n n z", "n p z"),
            ("BYzJoint", "B h) k G", "B h) i G"),
            ("BYzJoint", "BYzOne Q e o B h k", "BYzOne Q e o B h j"),
            ("BYzJoint", "BYzAll Q e o B h k", "BYzAll Q e o B h i"),
            ("BYzJoint", "B k ∧ BOFades", "B k ↔ BOFades"),
            ("BYzJoint", "i j k G C D F R", "i j k H C D F R"),
            ("BYzJoint", "∧ BYzMarks", "∨ BYzMarks"),
            ("BYzJoint", "BYzMarks Q e o B h k G", "BYzMarks Q e o B h k H"),
            ("BYzResult", "∧ BYzJoint", "∨ BYzJoint"),
        )
        terms = bodies({name for name, _, _ in edits})
        for name, original, changed in edits:
            with self.subTest(name=name, change=changed):
                self.assertIn(original, terms[name])
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, terms[name].replace(original, changed), clauses[name])

    def test_grid_and_endpoint_bindings(self):
        from review_moving_support import bodies, check_order, restrictions
        clauses = restrictions()
        edits = (
            ("BZaEval", "a i l", "a a l"),
            ("BZaEval", "m i n", "m l n"),
            ("BZaSign", "p o t r", "p e t r"),
            ("BZaSign", "r v e", "e v r"),
            ("BZaCell", "p t v", "p i v"),
            ("BZaCol", "c d i s", "c d p s"),
            ("BZaTimes", "G a b c d v", "G a b c a v"),
            ("BZaFold", "F b c d", "F b b d"),
            ("BZaSum", "BZaFold Q e o p F", "F"),
            ("BZaTrace", "p a b c d", "p e o c d"),
            ("BZaFour", "p i)", "p z)"),
            ("BZaPower", "BZaTrace Q e o p", "BZaTrace Q e o e"),
            ("BZaPair", "SameRow Q y r", "SameRow Q y z"),
            ("BZaPair", "SameRow Q x r ∧", "SameRow Q x r ∨"),
            ("BZaVia", "t b B b₁", "a b B b₁"),
            ("BZaVia", "F a₁ b₁ c₁ d₁ s", "F a₁ b₁ c₁ d s"),
            ("BZaOrbit", "q h r", "q t r"),
            ("BZaOrbit", "A l a", "A m a"),
            ("BZaOrbit", "B m b", "B l b"),
            ("BZaOrbit", "n f g", "n n g"),
            ("BZaOrbit", "γ i E", "γ k E"),
            ("BZaFourth", "s s q", "s t q"),
            ("BZaFourth", "d r j", "d q j"),
            ("BZaCore", "¬ BZaPair", "BZaPair"),
            ("BZaCore", "p x y z i) s", "p x x z i) s"),
            ("BZaCore", "g y n", "g x n"),
            ("BZaCore", "A B h p a", "o B h p a"),
            ("BZaCore", "b b v", "a b v"),
            ("BZaCore", "k q z", "g q z"),
            ("BZaCore", "z c m", "z i m"),
            ("BZaCore", "∃ T,", "∀ T,"),
            ("BZaCore", "∀ p a,", "∃ p a,"),
            ("BZaCore", "c e d", "c o d"),
            ("BZaOne", "∀ t,", "∃ t,"),
            ("BZaOne", "∃ N,", "∀ N,"),
            ("BZaOne", "A B h i t e k n", "o B h i t e k n"),
            ("BZaAll", "∀ p g H x,", "∃ p g H x,"),
            ("BZaAll", "p h g", "p g h"),
            ("BZaAll", "A B g) i H", "A B h) i H"),
            ("BZaAll", "H n x", "H p x"),
            ("BZaMarks", "∃ b,", "∀ b,"),
            ("BZaMarks", "∀ i j,", "∃ i j,"),
            ("BZaMarks", "i j k", "i j m"),
            ("BZaMarks", "F x y ∨ R x y", "F x y ∧ R x y"),
            ("BZaMarks", "G n a", "G p a"),
            ("BZaMarks", "n n z", "n p z"),
            ("BZaLast", "∀ q, CountPrime", "∃ q, CountPrime"),
            ("BZaLast", "Within Q e o q p", "Within Q e o q n"),
            ("BZaEdge", "∃ p, BZaLast", "∀ p, BZaLast"),
            ("BZaEdge", "∀ p, BZaLast", "∃ p, BZaLast"),
            ("BZaEdge", "BYyHit Q e o A B p k F G", "BYyHit Q e o A B n k F G"),
            ("BZaEdge", "F G n u", "F G p u"),
            ("BZaEdge", "m e n u", "m e n n"),
            ("BZaJoint", "n q → SameRow Q p q", "n q → SameRow Q p n"),
            ("BZaJoint", "p t) ∧", "p p) ∧"),
            ("BZaJoint", "A B h) k G", "A B h) i G"),
            ("BZaJoint", "BZaOne Q e o A B h k", "BZaOne Q e o o B h k"),
            ("BZaJoint", "BZaAll Q e o A B h k", "BZaAll Q e o A B h j"),
            ("BZaJoint", "B k ∧ BOFades", "B k ↔ BOFades"),
            ("BZaJoint", "i j k G C D F R", "i j k H C D F R"),
            ("BZaJoint", "∧ BZaMarks", "∨ BZaMarks"),
            ("BZaJoint", "BZaMarks Q e o A B h k G", "BZaMarks Q e o A B h k H"),
            ("BZaJoint", "∀ T U I J,", "∃ T U I J,"),
            ("BZaJoint", "j D R U J", "j D R U I"),
            ("BZaJoint", "I x y ∨ J x y) G", "I x y ∨ J x y) H"),
            ("BZaResult", "∧ BZaCore", "∨ BZaCore"),
            ("BZaResult", "∧ BZaJoint", "∨ BZaJoint"),
        )
        terms = bodies({name for name, _, _ in edits})
        for name, original, changed in edits:
            with self.subTest(name=name, change=changed):
                self.assertIn(original, terms[name])
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, terms[name].replace(original, changed), clauses[name])

    def test_support_and_signed_losses(self):
        from review_moving_support import bodies, check_order, restrictions
        clauses = restrictions()
        edits = (
            ("BFsInside", "∀ p,", "∃ p,"),
            ("BFsInside", "p n →", "p t →"),
            ("BFsKeep", "F n x", "F n o"),
            ("BFsKeep", "¬ C n", "C n"),
            ("BZbBand", "∀ n x,", "∃ n x,"),
            ("BZbBand", "k r n x", "k r b x"),
            ("BZbBand", "k d n x", "k d n y"),
            ("BZbBand", "Within Q e o b n", "Within Q e o n b"),
            ("BZbStep", "r e s", "r d s"),
            ("BZbStep", "d e j", "r e j"),
            ("BZbStep", "s u", "r u"),
            ("BZbStep", "k s j b F", "k s j u F"),
            ("BZbAt", "∀ a z,", "∃ a z,"),
            ("BZbAt", "a j →", "a m →"),
            ("BZbAt", "t a z", "t j z"),
            ("BZbAt", "m b e b", "m b e z"),
            ("BZbAt", "BFsInside Q e o z", "BFsInside Q e o t"),
            ("BZbFixed", "∃ b,", "∀ b,"),
            ("BZbFixed", "G j t m b", "G m t j b"),
            ("BZbUniform", "∃ b,", "∀ b,"),
            ("BZbUniform", "∀ j,", "∃ j,"),
            ("BZbUniform", "Within Q e o j g", "Within Q e o g j"),
            ("BZbUniform", "G j t m b", "G g t m b"),
            ("BZbSplit", "¬ BFsInside", "BFsInside"),
            ("BZbSplit", "∀ x u v,", "∃ x u v,"),
            ("BZbSplit", "u v x", "u v u"),
            ("BZbSplit", "m m j", "m e j"),
            ("BZbSplit", "j e n u", "j e n x"),
            ("BZbSplit", "m e n v", "m e n u"),
            ("BZbSplit", "m e n x", "m e n v"),
            ("BZbLeast", "¬ SameRow Q t o", "SameRow Q t o"),
            ("BZbLeast", "h t u", "t t u"),
            ("BZbLeast", "¬ BEBox", "BEBox"),
            ("BZbLeast", "∀ s v y,", "∃ s v y,"),
            ("BZbLeast", "Smaller Q e o s t", "CountDvd Q e o s t"),
            ("BZbLeast", "h s v", "h t v"),
            ("BZbLoss", "∀ p,", "∃ p,"),
            ("BZbLoss", "p t →", "p h →"),
            ("BZbLoss", "Within Q e o p n", "Within Q e o n p"),
            ("BZbLoss", "¬ CountDvd Q e o p h", "CountDvd Q e o p h"),
            ("BZbLoss", "p a t", "p a u"),
            ("BZbLoss", "¬ CountDvd Q e o p a", "CountDvd Q e o p a"),
            ("BZbLoss", "p v u", "p h u"),
            ("BZbLoss", "CountDvd Q e o p)", "CountDvd Q e o t)"),
            ("BZbLoss", "BFsInside Q e o u", "BFsInside Q e o v"),
            ("BZbLoss", "y z x", "y z t"),
            ("BZbLoss", "k z l", "m z l"),
            ("BZbLoss", "Smaller Q e o o l", "Within Q e o o l"),
            ("BZbFailure", "m n r t G", "m n g t G"),
            ("BZbFailure", "CountLength Q e o t j", "CountLength Q e o u j"),
            ("BZbFailure", "Smaller Q e o g j", "Within Q e o g j"),
            ("BZbFailure", "SameRow Q k m", "SameRow Q k e"),
            ("BZbFailure", "k x d", "m x d"),
            ("BZbFailure", "n n b", "n j b"),
            ("BZbFailure", "t u x k G", "t u x m G"),
            ("BZbSome", "∀ n,", "∃ n,"),
            ("BZbSome", "∃ j a z v,", "∀ j a z v,"),
            ("BZbSome", "r a z", "r j z"),
            ("BZbSome", "¬ BFsInside", "BFsInside"),
            ("BZbEvery", "∀ j a z v,", "∃ j a z v,"),
            ("BZbEvery", "j g →", "g j →"),
            ("BZbEvery", "¬ BFsInside", "BFsInside"),
            ("BZbStride", "p p d", "p u d"),
            ("BZbStride", "Smaller Q e o n d", "Within Q e o n d"),
            ("BZbStride", "G p a", "G n a"),
            ("BZbStride", "n p y", "n u y"),
            ("BZbStride", "a y z", "p y z"),
            ("BZbLate", "∀ g m,", "∃ g m,"),
            ("BZbLate", "∃ b,", "∀ b,"),
            ("BZbLate", "¬ BEBox", "BEBox"),
            ("BZbLate", "m n r g G", "m n g r G"),
            ("BZbCore", "∀ A B h,", "∃ A B h,"),
            ("BZbCore", "A B h) i G", "A B h) i F"),
            ("BZbCore", "BZbSplit Q e o t n G", "BZbSplit Q e o t n H"),
            ("BZbCore", "BZbStride Q e o G", "BZbStride Q e o H"),
            ("BZbCore", "∀ r,", "∃ r,"),
            ("BZbCore", "∀ g,", "∃ g,"),
            ("BZbCore", "G r g) ∧ BZbLate", "G r g) ∨ BZbLate"),
            ("BZbWindow", "Within Q e o k c", "Within Q e o c k"),
            ("BZbWindow", "Within Q e o d v", "Within Q e o v d"),
            ("BZbWindow", "n n v", "n n d"),
            ("BZbJoint", "IntrinsicSum Q u q v", "IntrinsicSum Q v q u"),
            ("BZbJoint", "BBGrowth Q e o G ∧", "BBGrowth Q e o G →"),
            ("BZbJoint", "BLWeight Q e o G p x", "BLWeight Q e o F p x"),
            ("BZbMarks", "∀ p,", "∃ p,"),
            ("BZbMarks", "p r →", "p h →"),
            ("BZbMarks", "¬ CountDvd Q e o p h", "CountDvd Q e o p h"),
            ("BZbMarks", "A B p F c d", "A B p G c d"),
            ("BZbMarks", "G p a", "G p c"),
            ("BZbMarks", "c a p", "c k p"),
            ("BZbMarks", "p p b", "p u b"),
            ("BZbMarks", "n p y", "n b y"),
            ("BZbMarks", "a y z", "c y z"),
        )
        terms = bodies({name for name, _, _ in edits})
        for name, original, changed in edits:
            with self.subTest(name=name, change=changed):
                self.assertIn(original, terms[name])
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, terms[name].replace(original, changed), clauses[name])

    def test_extra_conditions_on_column_scans(self):
        from review_moving_support import bodies, check_order, restrictions
        # Keep every previously checked phrase intact. These extra inputs
        # would still change the range or order of a universal scan.
        clauses = restrictions()
        additions = (
            ("BYzCore", "∃ b d s,", "¬ SameRow Q A o → "),
            ("BYzAll", "∀ p g H x,", "∀ b, rc_count Q e o b → "),
            ("BYzMarks", "∀ a y z,", "Within Q e o p n → "),
            ("BYzJoint", "∀ i j,", "BUIndependent Q e o o B k → "),
            ("BZaCore", "∃ s, BZaSum", "¬ SameRow Q p e → "),
            ("BZaCore", "BUCoeff Q e o A B h p a", "¬ BVNull Q e o p A → "),
            ("BZaOne", "∀ t,", "∃ T, rc_count Q e o T ∧ "),
            ("BZaAll", "∀ p g H x,", "∀ b, rc_count Q e o b → "),
            ("BZaMarks", "∀ a y z,", "Within Q e o p n → "),
            ("BZaEdge", "∀ p, BZaLast", "BUIndependent Q e o A B k → "),
            ("BZaJoint", "∀ i j,", "BOThin Q e o G → "),
            ("BZbAt", "BZbBand Q", "CountPrime Q e o a → "),
            ("BZbUniform", "∀ j,", "∃ T, rc_count Q e o T ∧ "),
            ("BZbLeast", "Smaller Q e o s t", "CountDvd Q e o s t → "),
            ("BZbLoss", "∀ a v,", "∃ k, rc_count Q e o k ∧ "),
            ("BZbEvery", "∀ j a z v,", "BOThin Q e o G → "),
            ("BZbStride", "G p a →", "¬ CountDvd Q e o p n → "),
            ("BZbCore", "∀ r,", "BOThin Q e o G → "),
        )
        terms = bodies({name for name, _, _ in additions})
        for name, before, extra in additions:
            with self.subTest(name=name):
                self.assertIn(before, terms[name])
                changed = terms[name].replace(before, extra + before)
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, changed, clauses[name])

    def test_restrictive_conclusions(self):
        from review_moving_support import bodies, joint_conclusions
        results = joint_conclusions()
        for name, statement in bodies(set(results), theorems=True).items():
            with self.subTest(name=name):
                self.assertTrue(" ".join(statement.split()).endswith(results[name]))
        # The extraction follows the pick inside the face. Check actual
        # proof dependencies separately from the statement and its name.
        for proof, supplier in (("byw_extract", "byu_extract"), ("byw_face", "bqt_pair"),
                                ("byw_joint", "byw_face"), ("byw_joint", "byw_extract"),
                                ("byv_extract", "byu_extract"), ("byu_extract", "bv_forget"),
                                ("byu_extract", "bt_pick"), ("byv_joint", "byv_face"),
                                ("byv_joint", "byv_extract")):
            self.assertIn(NS+supplier, self.data[NS+proof][3])
        self.assertNotIn(NS+"byv_grid", points.lock.closure(self.data, NS+"byv_extract"))

    def test_joint_hypotheses_visible(self):
        from review_moving_support import measurements, joint_inputs, joint_scope, mass_scope, column_inputs
        scopes = {name[len(NS):]: measurements(self.data, name) for name in self.data if name.startswith(NS)}
        args = {name: binders for name, _, binders in joint_inputs(self.data, self.args, scopes)}
        expected = {n[len(NS):] for n, row in self.data.items() if n.startswith(NS) and row[1] == "theorem"
                    and (joint_scope(scopes[n[len(NS):]]) or mass_scope(scopes[n[len(NS):]]))}
        self.assertEqual(set(args), expected)
        self.assertTrue({"bu_general", "bpf_chain", "byp_empty", "bzb_model", "byw_extract", "byw_face",
                         "byz_meet", "byz_joint", "bza_meet", "bza_joint", "bza_locked"} <= set(args))
        self.assertIn("BOFades", args["byv_face"]["fade"])
        self.assertIn("BUIndependent", args["byv_face"]["ind"])
        # Both extractions are visible in the wider loss review. Neither
        # extraction uses fading to recover its selection from a cell.
        for n in ("byv_extract", "byw_extract"):
            self.assertTrue(mass_scope(scopes[n]))
            self.assertFalse(joint_scope(scopes[n]))
        self.assertEqual(set(args["byv_extract"]["meet"]), {"BQtFace", "BUFree", "BYqBoth", "BYvFace"})
        self.assertNotIn("bzb_direct", args)
        self.assertIn("BUIndependent", args["byw_face"]["ind"])
        self.assertIn("BYwAll", args["byw_face"]["loss"])
        self.assertIn("BUFree", args["byw_extract"]["joint"])
        self.assertNotIn("BOFades", args["byw_extract"]["joint"])

        columns = dict(column_inputs(self.args, scopes))
        self.assertEqual(columns["bza_locked"], columns["bza_meet"])
        self.assertEqual(columns["bza_edge"]["first"], ["BCuList"])
        self.assertEqual(columns["bza_edge"]["second"], ["BCuList"])
        self.assertEqual(columns["bzb_outside"], columns["bzb_failure"])
        self.assertEqual(columns["bzb_together"], columns["bza_locked"])
        self.assertEqual(columns["bzb_cells"], columns["bzb_together"])
        self.assertIn("BZbUniform", columns["bzb_outside"]["uniform"])
        self.assertEqual(set(columns["bzb_outer"]["stride"]), {"BFsInside", "BFsKeep", "BKAt", "BOTotal"})
        self.assertEqual(set(columns["bzb_outer"]["lost"]), {"BFsInside", "BFsKeep", "BOTotal"})
        self.assertTrue({"BUCoeff", "BORepeat"} <= set(columns["bzb_uniform"]["path"]))
        # A reading on this row is a conclusion. Passing it through an
        # alias as a new hypothesis would assume part of that conclusion.
        for name, extra in (("bza_locked", "BZaEdge"), ("bzb_uniform", "BZbUniform"),
                            ("bzb_failure", "BZbLoss"), ("bzb_outer", "BZbLeast")):
            with self.subTest(name=name):
                self.args[NS+name].append(["extra", True, extra, [NS+extra]])
                try:
                    with self.assertRaisesRegex(ValueError, "Recheck named inputs in " + name):
                        dict(column_inputs(self.args, scopes))
                finally:
                    self.args[NS+name].pop()

    def test_rank_and_conjunction(self):
        rank, joint = NS+"byy_rank", NS+"byy_together"
        self.assertEqual(self.args[rank], self.args[joint])
        self.assertEqual(self.args[rank], self.args[NS+"bza_meet"])
        self.assertEqual(self.args[rank], self.args[NS+"bza_locked"])
        self.assertEqual(self.args[rank], self.args[NS+"bzb_together"])
        self.assertEqual(self.args[NS+"byy_match"], self.args[NS+"bza_edge"])
        base = self.args[NS+"bza_tests"]
        self.assertEqual(base, self.args[NS+"bza_pick"][:-1])
        uniform = self.args[NS+"bza_uniform"]
        thin = next(i for i, arg in enumerate(uniform) if arg[0] == "thin")
        self.assertEqual([arg for arg in base if arg[0] != "nh"], uniform[:thin])
        self.assertEqual([arg for arg in self.args[NS+"bzb_uniform"] if arg[0] not in {"t", "ht", "nt"}],
                         self.args[NS+"bzb_fixed"])
        self.assertEqual([arg for arg in self.args[NS+"bzb_failure"] if arg[0] not in {"m", "hm", "nm"}],
                         self.args[NS+"bzb_outside"])
        rank_deps = points.lock.closure(self.data, rank)
        joint_deps = points.lock.closure(self.data, joint)
        self.assertLess(rank_deps, joint_deps)
        self.assertEqual({n[len(NS):] for n in rank_deps if n.startswith(NS+"BYy")
                          and self.data[n][1] == "definition"},
                         {"BYyHit", "BYyFit", "BYySub", "BYyChecks"})
        self.assertTrue({NS+"BOFades", NS+"BYySmall", NS+"byy_value"} <= joint_deps-rank_deps)

    def test_column_proof_inputs(self):
        def parameters(name):
            return {arg: set(terms) for arg, _, _, terms in self.args[NS+name]}

        # Check the two directions before combining them. The uniform
        # estimate starts with thinness, the converse starts with a pick.
        self.assertIn(NS+"BOThin", parameters("bza_uniform")["thin"])
        self.assertIn(NS+"BMvPick", parameters("bza_pick")["pick"])
        self.assertIn(NS+"BZaAll", parameters("bza_marks")["all"])
        self.assertIn(NS+"BOThin", parameters("byz_uniform")["thin"])
        self.assertIn(NS+"BMvPick", parameters("byz_pick")["pick"])
        self.assertIn(NS+"BYzAll", parameters("byz_marks")["all"])
        for name in ("byz_pick", "byz_uniform", "byz_tests", "byz_marks", "byz_meet",
                     "bza_pick", "bza_uniform", "bza_tests", "bza_marks", "bza_meet",
                     "bza_edge", "bza_locked", "bzb_together"):
            with self.subTest(name=name):
                inputs = parameters(name)
                self.assertIn(NS+"BUMask", inputs["mask"])
                self.assertTrue({NS+"BUCoeff", NS+"BORepeat"} <= inputs["path"])
        for name in ("byz_prime", "byz_square", "bza_axis", "bza_axis_four", "bza_quartic"):
            with self.subTest(name=name):
                inputs = parameters(name)
                self.assertIn(NS+"BUMask", inputs["mask"])
                self.assertIn(NS+"CountDvd", inputs["keep"])
                self.assertIn(NS+"BUCoeff", inputs["obs" if name == "byz_prime" else "ab"])
        for name in ("byz_bound", "byz_moment"):
            with self.subTest(name=name):
                inputs = parameters(name)
                self.assertIn(NS+"CountDvd", inputs["odd"])
                self.assertNotIn("mask", inputs)

        self.assertIn(NS+"BVNull", parameters("bza_axis")["null"])
        self.assertIn(NS+"BVNull", parameters("bza_pay")["na"])
        self.assertNotIn(NS+"BVNull", set().union(*parameters("bza_quartic").values()))
        self.assertIn(NS+"BZaPair", parameters("bza_unpaired")["miss"])
        self.assertTrue({NS+"BZaSum", NS+"BZaFour"} <= parameters("bza_unpaired")["read"])
        self.assertTrue({NS+"BZaSum", NS+"BZaPower"} <= parameters("bza_upper")["read"])
        for name in ("bza_upper", "bza_unpaired"):
            inputs = set().union(*parameters(name).values())
            self.assertIn(NS+"CountPrime", inputs)
            self.assertFalse({NS+"BUMask", NS+"CountDvd", NS+"BUCoeff"} & inputs)

    def test_support_proof_suppliers(self):
        for proof, suppliers in (
            ("bzb_restore", ("row_count_descent", "be_blank", "be_more", "be_add")),
            ("bzb_filter", ("bzb_restore", "byz_shift")),
            ("bzb_diff", ("bzb_restore", "bsp_diff_total", "be_stride", "be_earlier")),
            ("bzb_walk", ("bzb_diff", "bzb_walk_start", "bfs_diff")),
            ("bzb_base", ("bfs_order", "be_prefix")),
            ("bzb_fixed", ("bzb_above", "bzb_small", "bzb_peel")),
            ("bzb_uniform", ("bzb_fixed", "bzb_base")),
            ("bzb_least", ("bzb_search", "bfs_prefix", "count_common_multiple")),
            ("bzb_loss", ("bzb_sign", "bzb_needed", "bzb_delete")),
            ("bzb_failure", ("bzb_least", "bzb_loss")),
            ("bzb_split", ("bfs_totals", "byj_compare")),
            ("bzb_outer", ("bfs_stable", "bsim_prefix")),
            ("bzb_core", ("bzb_uniform", "bzb_failure", "bzb_outer", "bzb_split", "bsp_factor")),
            ("bzb_together", ("byy_rank", "byy_spectrum", "bzb_core", "bzb_cells")),
        ):
            with self.subTest(proof=proof):
                self.assertTrue({NS+n for n in suppliers} <= set(self.data[NS+proof][3]))

    def test_four_column_proof_suppliers(self):
        for proof, suppliers in (
            ("bza_singleton", ("bza_separate", "bza_cancel", "bza_line")),
            ("bza_unpaired", ("bza_singleton",)),
            ("bza_upper", ("bza_pairs", "bza_unpaired", "bza_spread")),
            ("bza_pay", ("bza_four", "bza_pack", "bza_orbit_at")),
            ("bza_axis", ("bza_axis_mask", "byz_square", "bza_trace", "byz_prime")),
            ("bza_quartic", ("bza_axis_four", "bza_trace", "byz_prime", "bza_cost", "bza_upper")),
            ("bza_edge", ("bza_eventually", "bza_tests", "byy_test", "byy_spectrum")),
            ("bza_locked", ("bza_edge", "byy_rank")),
            ("bza_joint", ("bza_meet", "bza_locked", "bza_tests", "bza_last_unique")),
        ):
            with self.subTest(proof=proof):
                self.assertTrue({NS+n for n in suppliers} <= set(self.data[NS+proof][3]))

    def test_actual_premises(self):
        from review_moving_support import measurements
        direct = measurements(self.data, audit.CORE_ENTRY)
        self.assertTrue({"BZbCore", "BUCoeff", "BUMask", "BORepeat", "BZbUniform", "BZbAt",
                         "BZbBand", "BZbFailure", "BZbLeast", "BZbLoss", "BZbSplit", "BKAt"} <= direct)
        together = measurements(self.data, NS+"bzb_together")
        self.assertTrue({"BUIndependent", "BZbMarks", "BZbLate", "BYySub",
                         "BZbLeast", "BZbLoss", "BARead", "BKAt", "BOTotal"} <= together)
        self.assertFalse({"BOFades", "BOThin", "BUBSD", "BYyHit"} & together)
        self.assertIn("BYyHit", measurements(self.data, NS+"bzb_cells"))
        grid = measurements(self.data, NS+"bza_core")
        self.assertTrue({"BZaCore", "BUCoeff", "BUMask", "BZaTrace", "BZaPower",
                         "BZaSum", "BZaFold", "BZaSign", "BZaEval", "BZaCell", "BYzSum"} <= grid)
        self.assertFalse({"BUIndependent", "BUFree", "BOThin", "BUBSD", "BOFades", "BYzMarks", "BZaMarks"} & direct)
        for name in ("BZbLeast", "BZbLoss", "BZbFailure", "BZbSplit", "BZbUniform", "BZbAt",
                     "BZbLate", "BZbSome", "BZbEvery"):
            scope = measurements(self.data, NS+name)
            self.assertTrue({"BFsKeep", "BFsInside", "BOTotal", "BEBox"} <= scope)
            self.assertFalse({"BUCoeff", "BORepeat", "BOThin", "BOFades", "BUIndependent"} & scope)
        for name in ("BYzTrace", "BYzEqual", "byz_bound", "byz_moment", "BZaEval", "BZaCell",
                     "BZaPower", "bza_unpaired", "bza_upper", "bza_orbit", "bza_four"):
            scope = measurements(self.data, NS+name)
            self.assertFalse({"BUMask", "BUCoeff", "BORepeat", "BUIndependent", "BOFades"} & scope)
        for name in ("BYzOne", "BYzAll", "BZaOne", "BZaAll"):
            scope = measurements(self.data, NS+name)
            self.assertTrue({"BUCoeff", "BORepeat", "BOTotal", "BEBox"} <= scope)
            self.assertFalse({"BUIndependent", "BOThin", "BOFades", "BYyHit"} & scope)
        marked = measurements(self.data, NS+"BYzMarks")
        self.assertTrue({"BMvRead", "BYyHit", "BCuList"} <= marked)
        self.assertFalse({"BUIndependent", "BOThin", "BOFades", "BYyChecks"} & marked)
        joint = measurements(self.data, NS+"BYzJoint")
        self.assertTrue({"BYzOne", "BYzAll", "BYzMarks", "BYyChecks", "BUIndependent", "BOFades"} <= joint)
        self.assertNotIn("BUBSD", joint)
        marked = measurements(self.data, NS+"BZaMarks")
        self.assertTrue({"BMvRead", "BYyHit", "BCuList"} <= marked)
        self.assertFalse({"BUIndependent", "BOThin", "BOFades", "BYyChecks"} & marked)
        edge = measurements(self.data, NS+"BZaEdge")
        self.assertTrue({"BZaLast", "BYyHit", "BMvRead", "BOTotal", "BEBox"} <= edge)
        self.assertFalse({"BUFree", "BUIndependent", "BOThin", "BOFades", "BYyFit", "BYyChecks"} & edge)
        joint = measurements(self.data, NS+"BZaJoint")
        self.assertTrue({"BZaOne", "BZaAll", "BZaMarks", "BYyChecks", "BZaEdge", "BYySub",
                         "BUIndependent", "BOFades"} <= joint)
        self.assertNotIn("BUBSD", joint)
        for name in ("BYyHit", "BYyFit"):
            scope = measurements(self.data, NS+name)
            self.assertFalse({"BUFree", "BUPoint", "BUIndependent", "BOFades", "BOThin"} & scope)
        joint = measurements(self.data, NS+"BYyJoint")
        self.assertTrue({"BYyHit", "BYyChange", "BYySmall", "BUIndependent", "BOFades"} <= joint)
        self.assertNotIn("BUBSD", joint)
        for name in ("byy_rank", "byy_together", "byz_meet", "byz_tests", "bza_meet", "bza_tests",
                     "bza_edge", "bza_locked"):
            premises = {term for _, _, _, terms in self.args[NS+name] for term in terms}
            self.assertIn(NS+"BORepeat", premises)
            self.assertFalse({NS+n for n in ("BUIndependent", "BOFades", "BOThin", "BYyHit", "BYySmall",
                                                       "BYzOne", "BYzAll", "BYzMarks", "BYyChecks",
                                                       "BZaOne", "BZaAll", "BZaMarks", "BZaEdge")} & premises)
        for name in self.kinds:
            if self.kinds[name] == "theorem":
                for arg, _, _, terms in self.args[name]:
                    with self.subTest(name=name, arg=arg):
                        self.assertFalse({NS+n for n in ("BUBSD", "BUClaim", "BUStep")} & set(terms))


if __name__ == "__main__":
    unittest.main()
