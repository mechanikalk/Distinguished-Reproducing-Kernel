"""Offline controls for prime endpoints, the two proof paths and the shared guard."""
import json
import sys
import unittest
from itertools import product
from unittest.mock import patch

import check_prime as audit

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class PrimeEndpoints(unittest.TestCase):
    """Small exact checks of the identity-column calculation, outside the Lean proof."""

    @staticmethod
    def walk(z, norms):
        u, h, v, g = 1, 0, 0, 1
        for n in norms:
            u, h, v, g = (z + n) * u + h, z * u + h, (z + n) * v + g, z * v + g
        return u + g

    def test_one_edge(self):
        for p, z in product(((1, 1), (2, 1), (3, 0), (2, 3)), range(-16, 3)):
            a, b = p
            n = a*a + b*b
            for x, y in ((a, b), (-a, -b), (-b, a), (b, -a)):
                trace = self.walk(z, [x*x + y*y])
                self.assertEqual(trace, z + n + 1)
                self.assertEqual(trace == 0, -z == n + 1)

    def test_repeating_the_zero_trace_step(self):
        for n in (2, 5, 9, 13):
            z = -1 - n
            self.assertEqual(self.walk(z, [n]), 0)
            self.assertEqual(self.walk(z, [n, n]), -2 * n)
            self.assertNotEqual(self.walk(z, [n, n]), 0)

    def test_recurrence_and_exact_parity(self):
        for n, z in product((2, 5, 9, 13), range(-16, 3)):
            reads = [self.walk(z, [n] * k) for k in range(11)]
            self.assertEqual(reads[:2], [2, z + n + 1])
            for a, b, c in zip(reads, reads[1:], reads[2:]):
                self.assertEqual(c + n * a, reads[1] * b)
            if reads[1] == 0:
                for k, t in enumerate(reads):
                    self.assertEqual(t == 0, k % 2 == 1)
                    if k % 2 == 0:
                        self.assertEqual(t, 2 * (-n) ** (k // 2))

    def test_identity_and_composite_are_different(self):
        # The empty walk has unit endpoint. Two prime edges give norm ten.
        self.assertEqual(self.walk(-2, []), 2)
        self.assertEqual(self.walk(-11, [2, 5]), 33)
        self.assertEqual(self.walk(-11, [5, 2]), 33)
        self.assertNotEqual(self.walk(-11, [2, 5]), -11 + 2 * 5 + 1)


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 130)
        self.assertEqual(sources, audit.ho.files())
        with patch.object(audit, "HO_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed observable reference"):
                audit.prelude()
        with patch.object(audit.ho, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed observable sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.PROBE_TRACE, audit.ho.LIVE):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.TRACE, audit.COMPARE, audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HJWalk.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HJWalk", script)
        self.assertIn("Corrupted hj_return proof rejected", script)
        self.assertIn("Corrupted proof accepted", script)
        self.assertIn(audit.lock.kernel_probe(audit.PUBLIC), script)
        self.assertEqual(writes["roots"].splitlines(), [*kinds[:-1], audit.WRITE, audit.MODEL])
        general = script.split("let general ← collect src [", 1)[1].split("]", 1)[0]
        for n in audit.general_roots(kinds):
            self.assertIn(n, general)
        self.assertNotIn(audit.MODEL, general)
        self.assertIn("replay general", script)
        self.assertIn("replay input", script)
        self.assertIn("replay part", script)

    def test_no_other_external_imports(self):
        for dep in ("Mathlib", "Init", "Lean", "Std", "RHProbeWalk", "HOEigen", "HTReturn"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HOReturn"})


class PrimeInventory(unittest.TestCase):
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

    def scopes(self):
        return {n: audit.lock.closure(self.data, n)
                for n in (audit.ENTRY, *audit.ARITHMETIC, audit.PATTERN, audit.HIT,
                          audit.COMPARE, audit.ho.LIVE, audit.SIGHT, audit.BRIDGE)}

    def test_increment_from_the_two_predecessor_ledgers(self):
        entry = audit.lock.closure(self.data, audit.ENTRY)
        older = {r[0] for r in json.loads(read_kernel(audit.ho.SAVED))[0]}
        incidence = {r[0] for r in json.loads(read_kernel(audit.ho.hp.incidence.SAVED))[0]}
        local = set(audit.declarations(audit.files())) - {audit.MODEL}
        self.assertEqual(len(entry & older), 3372)
        self.assertEqual(len((entry - older) & incidence), 146)
        self.assertEqual(entry & local, local)
        self.assertFalse(local & (older | incidence))
        # Prior local proofs outside the two recorded closures, reached through
        # the same imports. No other direct or indirect supplier may enter.
        other = """CommonGenerator Divides LinearSet Smaller cofactor_class continuant
            continuant_step count_remainder count_round divides_self divides_trans
            gaussian_division generator_cancel lattice_linear linear_pull linear_push
            linear_remainder multiples_linear prime_match prime_misses_unit product_unit
            real_double round_pair second_start small_sum smaller_cancel square_small
            whole_round""".split()
        self.assertEqual(entry - local - older - incidence, {audit.NS + n for n in other})

    def test_predecessor_and_separate_imports(self):
        self.assertEqual(audit.files()[:130], audit.prelude())
        self.assertEqual(self.summary["ho_summary_sha256"], audit.HO_LEDGER)
        original = audit.imports

        def duplicate(path):
            deps = original(path)
            return deps + ["HOReturn"] if path.stem == "HJWalk" else deps

        with patch.object(audit, "imports", side_effect=duplicate):
            with self.assertRaisesRegex(ValueError, "imports from the walk and observable"):
                audit.files()

    def test_public_route(self):
        for n in (audit.TRACE, audit.COMPARE, audit.ho.LIVE):
            scopes = self.scopes()
            scopes[audit.ENTRY].remove(n)
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "public comparison"):
                audit.prime_route(scopes)

    def test_both_sides_of_comparison(self):
        for n in (audit.TRACE, audit.ho.LIVE, audit.PROBE_TRACE, audit.NS + "HOEigen"):
            scopes = self.scopes()
            scopes[audit.COMPARE].remove(n)
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Comparison needs"):
                audit.prime_route(scopes)

    def test_missing_input_to_prime_calculation(self):
        for n in (audit.PROBE_TRACE, audit.PROBE, audit.WALK, audit.PRIME, audit.ho.PROBE):
            scopes = self.scopes()
            scopes[audit.TRACE].remove(n)
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Missing original"):
                audit.prime_route(scopes)

    def test_trace_uses_original_definition_in_its_statement(self):
        self.data[audit.TRACE][4].remove(audit.PROBE_TRACE)
        self.rejected("lacks the original trace")

    def test_comparison_is_exposed(self):
        for name, symbol, reason in (
                (audit.MODEL, audit.NS + "HJHit", "joint witness"),
                (audit.ENTRY, audit.NS + "HOEigen", "trace or state"),
                (audit.ODD, audit.JOINT + "rpow_at", "trace or power")):
            with self.subTest(name=name):
                row = self.data[name][4]
                saved = list(row)
                row.remove(symbol)
                self.rejected(reason)
                row[:] = saved

    def test_no_spectral_input_to_trace(self):
        for name in ("HOAction", "HTAction", "GraphNull", "HOEigen", "HPMode", "HODiagonal",
                     "ho_diagonal", "ho_live", "incidence_line", "PathTrace", "probe_trace_iff"):
            scopes = self.scopes()
            scopes[audit.TRACE].add(audit.NS + name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Trace assumes"):
                audit.prime_route(scopes)

    def test_no_prime_input_to_observable(self):
        for n in (audit.PRIME, audit.PROBE, audit.TRACE, audit.WALK, audit.COMPARE, audit.PROBE_TRACE,
                  audit.ho.DIAG, audit.ho.PROBE):
            scopes = self.scopes()
            scopes[audit.ho.LIVE].add(n)
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Observable result assumes"):
                audit.prime_route(scopes)

    def test_prime_powers_are_independent(self):
        for n in audit.ARITHMETIC:
            scopes = self.scopes()
            scopes[n].add(audit.ho.LIVE)
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Trace assumes"):
                audit.prime_route(scopes)

    def test_comparison_and_hit_use_their_witnesses(self):
        for target, needed, message in (
                (audit.PATTERN, (audit.ODD, audit.COMPARE), "parity comparison"),
                (audit.HIT, audit.WITNESSES, "centered walk witnesses")):
            for n in needed:
                scopes = self.scopes()
                scopes[target].remove(n)
                with self.subTest(name=n), self.assertRaisesRegex(ValueError, message):
                    audit.prime_route(scopes)

    def test_no_other_trace_or_zeta(self):
        for name in ("residual_trace", "prime_probe_return", "incidence_trace_return",
                     "TraceApproach", "residual_zero", "zeta_return"):
            scopes = self.scopes()
            scopes[audit.ENTRY].add(audit.NS + name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "earlier trace"):
                audit.prime_route(scopes)

    def test_incidence_is_a_final_comparison(self):
        for n in (audit.BRIDGE, audit.PATTERN, *audit.JOIN):
            scopes = self.scopes()
            scopes[audit.SIGHT].remove(n)
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "visible-join comparison"):
                audit.prime_route(scopes)
        for target in (audit.COMPARE, audit.PATTERN, audit.HIT, audit.ho.LIVE):
            scopes = self.scopes()
            scopes[target].add(audit.BRIDGE)
            with self.subTest(name=target), self.assertRaisesRegex(ValueError, "Early use"):
                audit.prime_route(scopes)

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

    def test_model_instantiates_the_public_result(self):
        self.data[audit.MODEL][3].remove(audit.ENTRY)
        self.rejected("Model must instantiate")

    def test_model_cannot_bypass_closed_field(self):
        # Already reachable via polar_closed, so recorded group sizes stay fixed.
        self.data[audit.MODEL][3].append("Nat")
        self.rejected("Additional supplier")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[audit.COMPARE][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_input_supplier(self):
        self.data[audit.TRACE][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
