"""Negative controls for the count package. No Lean process is launched."""
import gzip
import json
import unittest

import check_counts as audit


def read_kernel(folder, filename="kernel.json.gz"):
    return gzip.decompress((folder / filename).read_bytes())


class LockedBoundary(unittest.TestCase):
    """Exercise the dependency filters against the immutable reference."""

    @classmethod
    def setUpClass(cls):
        raw = read_kernel(audit.lock.SAVED, "direct-kernel.json.gz")
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.anchor = audit.lock.ANCHOR
        audit.lock.validate(cls.data, {r[0]: r[1] for r in records}, [cls.anchor])

    def check(self, data, root):
        return audit.foundation(data, [root], {root: audit.lock.closure(data, root)})

    def test_inherited_rules_are_listed(self):
        result = self.check(self.data, self.anchor)
        inherited = result["inherited"]
        for name in ("And", "Or", "Exists", "Eq", "Iff", "Eq.rec", "Bool"):
            self.assertEqual(inherited[name]["source"], "host")
        self.assertEqual(result["host_declarations"], 82)
        self.assertEqual(result["project_primitives"], 14)
        self.assertEqual(len(result["generated_recursors"]), 13)
        self.assertIn("Iff.rec", result["generated_recursors"])
        self.assertIn(audit.JOINT + "ag_laws.rec", result["generated_recursors"])

    def test_transitive_host_dependency(self):
        entry, helper = audit.NS + "candidate", audit.NS + "auxiliary"
        for dep in ("NewHost.elim", "Nat", "_private.Init.Example.0.helper"):
            with self.subTest(dep=dep):
                data = dict(self.data)
                data[entry] = [entry, "theorem", "", [self.anchor, helper], []]
                data[helper] = [helper, "theorem", "", [dep], []]
                data[dep] = [dep, "definition", "", [], []]
                with self.assertRaisesRegex(ValueError, "Additional host declarations"):
                    self.check(data, entry)

    def test_project_namespace_does_not_hide_new_primitives(self):
        entry = audit.NS + "candidate"
        for prefix in (audit.NS, "Contact."):
            for kind in ("inductive", "constructor", "recursor"):
                with self.subTest(prefix=prefix, kind=kind):
                    name = prefix + "NewRule"
                    data = dict(self.data)
                    data[entry] = [entry, "theorem", "", [self.anchor, name], []]
                    data[name] = [name, kind, "", [], []]
                    with self.assertRaisesRegex(ValueError, "Additional project primitives"):
                        self.check(data, entry)

    def test_import_headers(self):
        tail = "\n\nset_option autoImplicit false\n"
        approved = {"CountGaussian", "RHGCD"}
        audit.lock.local_header("import RHGCD" + tail, approved)
        for header in ("import Init", "import Mathlib", "import Std", "public import Lean",
                       "import Lean.Meta", "import Unknown", "import RHGCD\nimport Init"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + tail, approved)


class CountInventory(unittest.TestCase):
    """Mutate only in-memory copies of the package's saved kernel output."""

    @classmethod
    def setUpClass(cls):
        cls.raw = read_kernel(audit.SAVED)
        cls.summary = audit.inventory(cls.raw)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in self.rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inventory(json.dumps(self.kernel).encode())

    def test_saved_sources_and_inventory(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.summary["other_helpers"], [])
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))

    def reached(self, short):
        return {n.split(".")[-1] for n in audit.lock.closure(self.data, audit.NS + short)}

    def test_factor_records_start_with_motions(self):
        for name in ("CountFactorization", "CountLength", "CountMultiplicity"):
            deps = self.reached(name)
            self.assertTrue({"CountMotion", "ImmediateRowImage", "pmv_pair"} <= deps)
            self.assertFalse({"CountPrime", "CountDvd", "GreatestPower", "PrimeWeight",
                              "am_mul", "rpow_at"} & deps)
        self.assertTrue({"count_euclid", "count_motion_iff"} <= self.reached("tally_strip"))
        self.assertTrue({"tally_strip", "multiplicity_support", "multiplicity_cancel"} <=
                        self.reached("factorization_iff"))
        self.assertTrue({"rpow_at", "CountDvd"} <= self.reached("GreatestPower"))
        self.assertNotIn("CountMultiplicity", self.reached("GreatestPower"))

    def test_two_squares_suppliers(self):
        deps = self.reached("count_two_squares")
        self.assertTrue({"count_odd_fixed", "partner_total", "pairing_single",
                         "fixed_root_exclusion", "root_signed_squares", "norm_remove_pair",
                         "count_prime_three_mod_four", "tally_strip"} <= deps)
        self.assertFalse({"CountMultiplicity", "TurnRoot", "CountPrime"} &
                         self.reached("SignedSquares"))
        self.assertFalse({"SignedSquares", "CountPrime", "GaussianSplit"} &
                         self.reached("TurnRoot"))

    def test_inverse_and_divisor_readings(self):
        self.assertTrue({"count_inverse", "count_bezout", "residue_exists", "crt_congruence"}
                        <= self.reached("count_crt"))
        self.assertTrue({"cd_decide", "unit_residue_decide", "count_read_unique",
                         "readings_unit", "count_inverse_iff"} <= self.reached("count_readings"))
        for name in ("DivisorRead", "CountTotient"):
            self.assertFalse({"CountPrime", "PrimeTally", "CountMotion"} & self.reached(name))

    def test_public_conjunction(self):
        parts = {"CountOrigins", "CountArithmetic", "CountQuadraticLaws",
                 "CountFactorLaws", "CountRemainderLaws", "CountSquareLaws",
                 "CountReadings", "CountAgreement"}
        result = audit.NS + "CountResult"
        self.assertEqual(set(self.data[result][3]), {"And"} | {audit.NS + p for p in parts})
        for root in (audit.ENTRY, audit.MODEL):
            self.assertIn(result, self.data[root][4])
        self.assertNotIn("PrimeWeight", self.reached("CountResult"))
        self.assertTrue({"count_origins", "count_arithmetic", "count_quadratic_laws",
                         "count_factor_laws", "count_remainder_laws", "count_square_laws",
                         "count_readings", "count_agreement"} <= self.reached("count_return"))

    def test_independent_prime_tests(self):
        self.assertTrue({"divisor_detect", "totient_detect", "divisor_prime",
                         "totient_prime", "length_prime", "count_image_prime",
                         "divisor_read_exists", "totient_exists", "tally_exists"} <=
                        self.reached("count_agreement"))
        self.assertNotIn("totient_prime", self.reached("totient_detect"))
        self.assertNotIn("divisor_prime", self.reached("divisor_detect"))
        self.assertFalse({"CountPrime", "CountCover", "DivisorRead", "CountTotient"} &
                         self.reached("CountLength"))

    def test_independent_generators(self):
        # A definition and a proof comparing two definitions have different
        # dependencies. Check the actual transitive closures of the former.
        families = {"rc_count", "Whole", "Gaussian", "ZRational", "UnitField",
                    "UnitSteps", "TurnGrid", "GridRatio", "Turn"}
        expected = {
            "rc_count": {"rc_count"},
            "UnitField": {"UnitField"},
            "UnitSteps": {"UnitSteps"},
            "Turn": {"Turn"},
            "TurnGrid": {"TurnGrid"},
            "GridRatio": {"GridRatio", "TurnGrid"},
            "Whole": {"Whole", "rc_count"},
            "Gaussian": {"Gaussian", "Whole", "rc_count"},
            "ZRational": {"ZRational", "Whole", "rc_count"},
        }
        for name, wanted in expected.items():
            with self.subTest(name=name):
                root = (audit.JOINT if name == "rc_count" else audit.NS) + name
                scope = audit.lock.closure(self.data, root)
                self.assertEqual({n.split(".")[-1] for n in scope} & families, wanted)
        # Selection itself uses internal counting in the degree proof.
        self.assertIn(audit.JOINT + "rc_count", audit.lock.closure(self.data, audit.lock.ANCHOR))

    def test_routes_reach_public_proof(self):
        scope = audit.lock.closure(self.data, audit.ENTRY)
        for name in ("grid_count", "grid_gaussian", "grid_field", "grid_ratio_steps",
                     "grid_field_intersection", "grid_field_separate", "field_steps",
                     "field_rational", "turn_exists"):
            self.assertIn(audit.NS + name, scope)

    def test_prime_suppliers(self):
        proof = audit.lock.closure(self.data, audit.NS + "count_primes_unbounded")
        for name in ("count_prime_factor", "count_common_multiple", "cd_diff", "factor_one"):
            self.assertIn(audit.NS + name, proof)
        self.assertFalse(any(n.endswith(".DistinctAxis") for n in proof))
        names = {n.split(".")[-1] for n in self.data[audit.NS + "CountPrime"][3]}
        self.assertEqual(names, {"rc_count", "SameRow", "am_mul", "And", "Not", "Or"})

    def test_changed_return_equation(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_support(self):
        self.data[audit.NS + "SameViews"][3].append("And")
        self.rejected("Changed selection dependency")

    def test_model_is_closed(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[audit.NS + "count_common_multiple"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_prime_supplier(self):
        self.data[audit.NS + "count_primes_unbounded"][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
