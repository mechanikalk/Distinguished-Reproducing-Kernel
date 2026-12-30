"""Check chord returns, signed multiplicity, shared witnesses and proof dependencies."""
import gzip
import json
import unittest

import readings

import check_chord_return as audit
from check_chord_return import BRANCH, NS, points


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
                          if not name.startswith("bsd-chord-return/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byr_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byp_rank", "BYpSpan", "BYpQuiet", "byq_joint", "BOThin",
                  "BUIndependent", "BUBSD", "BOFades", "BUCoeff"):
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
        self.data[audit.ENTRY][3].remove(NS+"byq_core")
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
        from review_chord_return import same_row_mentions, target_references, measurements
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
        from review_chord_return import measurements
        statement = measurements(self.data, audit.CORE_ENTRY)
        for name in ("BUFree", "BUSpan", "BUClosed", "BULine", "BVPick", "BYrMarks",
                     "BYrTriple", "BCuList", "BCuMember"):
            self.assertIn(name, statement)
        proof = points.lock.closure(self.data, audit.CORE_ENTRY)
        for name in ("BYrSide", "BYrBack"):
            self.assertIn(NS+name, proof)
            self.assertNotIn(name, statement)
        for name in ("BUCoeff", "BOThin", "BOFades", "BUBSD", "BUIndependent"):
            self.assertNotIn(NS+name, proof)
        change = measurements(self.data, NS+"BYrChange")
        self.assertTrue({"BUCoeff", "BOTotal", "BLRest", "BVLeft"} <= change)
        self.assertFalse({"BUFree", "BUChain", "BOFades"} & change)

    def test_quantifiers_and_shared_witnesses(self):
        from review_chord_return import bodies
        terms = {name: " ".join(body.split()) for name, body in bodies(
            {"BYrCore", "BYrJoint", "BYrChange", "BYrIncrement", "BYrMarks", "BYrTriple"}).items()}
        self.assertIn("∀ x, BUSpan Q e o A B C r x → ¬ C x →", terms["BYrCore"])
        self.assertIn("BULine Q e o A B x x z → ¬ C z ∧ BUFree Q e o A B C z", terms["BYrCore"])
        self.assertIn("BUFree Q e o A B H x → IntrinsicSum Q y b o → BYrTriple Q e o A B x y b T U",
                      terms["BYrMarks"])
        for sign in ("b", "y"):
            self.assertIn("BCuSide Q e o A B x "+sign+" F a c", terms["BYrTriple"])
        joint = terms["BYrJoint"]
        self.assertLess(joint.index("∀ s C F G i n"), joint.index("∀ k x b"))
        self.assertLess(joint.index("∃ H m N l"), joint.index("BVOutside"))
        self.assertIn("BYrTriple Q e o A B x y b G H", joint)
        self.assertIn("(∀ a c, G a c → H a c)", joint)
        self.assertIn("IntrinsicSum Q n n l ∧ IntrinsicSum Q l n N", joint)
        self.assertIn("BYrChange Q e o A B h n l N G H", joint)
        self.assertIn("IntrinsicSum Q c n t ∧ IntrinsicSum Q d N t ∧ IntrinsicSum Q d l c",
                      terms["BYrChange"])
        self.assertIn("BORepeat Q e o (BUCoeff Q e o A B h) i F → IntrinsicSum Q i e j → "
                      "BORepeat Q e o (BUCoeff Q e o A B h) j G", terms["BYrIncrement"])
        self.assertIn("IntrinsicSum Q v s u", terms["BYrIncrement"])
        self.assertIn("IntrinsicSum Q x t y ∧ IntrinsicSum Q u e y", terms["BYrIncrement"])

    def test_advancement_conditions(self):
        from review_chord_return import advancement, measurements
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        self.assertEqual({name for name, _, _ in advancement(scopes)},
                         {"bcn_sample", "bcn_marks", "bop_slice", "bsp_span"})


class Finite(unittest.TestCase):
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
