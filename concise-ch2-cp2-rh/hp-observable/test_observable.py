"""Offline controls for the observable restriction. No Lean process is launched."""
import json
import sys
import unittest
from itertools import product
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import Mock, patch

import check_observable as audit

# Prefer the signed package over audit/test_transport.py.
sys.path.insert(0, str(audit.ht.HERE))
from test_transport import LockedBoundary, read_kernel


class ObservableSlots(unittest.TestCase):
    """Exact small cases for a repeated edge. No Python value enters a proof."""

    @staticmethod
    def dot(u, v):
        # Gaussian integer pairing, linear in the first input.
        (a, b), (c, d) = u, v
        return a * c + b * d, b * c - a * d

    def pair(self, u, v):
        x, y = self.dot(u[0], v[0]), self.dot(u[1], v[1])
        return x[0] + y[0], x[1] + y[1]

    def test_missed_directions(self):
        # With p = 1+i the two discrepancies are x and -conj(p)x.
        zero, one, p = (0, 0), (1, 0), (1, 1)
        missed_in, missed_out = (one, zero), (p, one)
        self.assertEqual(self.pair(missed_in, missed_in), one)
        self.assertEqual(self.pair(missed_out, missed_out), (3, 0))
        for a, b in product(range(-2, 3), repeat=2):
            x = a, b
            trial, response = (zero, x), (x, (-a - b, a - b))
            self.assertEqual(self.pair(trial, missed_in), zero)
            self.assertEqual(self.pair(response, missed_out), zero)
            self.assertEqual(self.pair(response, response), (3 * (a*a + b*b), 0))
            # Adding a blind input component preserves all trial tests.
            shifted = one, x
            self.assertEqual(self.pair(shifted, trial), self.pair(trial, trial))
            self.assertNotEqual(self.pair(shifted, missed_in), zero)

    def test_adjoint_and_square(self):
        # In the two visible directions the pairing weights are 1 and 3.
        def pair(u, v):
            return u[0] * v[0] + 3 * u[1] * v[1]

        def action(u):
            return 3 * u[1], u[0]

        states = list(product(range(-2, 3), repeat=2))
        for u in states:
            self.assertEqual(action(action(u)), (3 * u[0], 3 * u[1]))
            self.assertEqual(action(u) == (0, 0), u == (0, 0))
            for v in states:
                self.assertEqual(pair(action(u), v), pair(u, action(v)))
        self.assertNotEqual(pair((0, 1), (0, 1)), pair((1, 0), (1, 0)))

    def test_shifted_action(self):
        for q, h, u, v in product(range(1, 10), range(-4, 5), range(-2, 3), range(-2, 3)):
            if q != h * h:
                y = Fraction(u + h * v, q - h * h)
                x = v + h * y
                self.assertEqual((q * y - h * x, x - h * y), (u, v))
            else:
                # The coordinates of every reachable target obey u + hv = 0.
                x, y = u, v
                self.assertEqual(q * y - h * x + h * (x - h * y), 0)
                self.assertNotEqual(1 + h * 0, 0)

    def test_transport_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 114)
        self.assertEqual(sources, audit.ht.files())
        with patch.object(audit, "HT_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed transport reference"):
                audit.prelude()
        with patch.object(audit.ht, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed transport sources"):
                audit.prelude()

    def test_single_import_from_transport(self):
        original = audit.imports

        def extra_import(path):
            deps = list(original(path))
            return deps + ["HTReturn"] if path.stem == "HOAdjoint" else deps

        with patch.object(audit, "imports", side_effect=extra_import):
            with self.assertRaisesRegex(ValueError, "import from paired transport"):
                audit.files()
        for dep in ("Mathlib", "Init", "Lean", "Std", "RHPolarSelection"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HTReturn"})


class GuardControls(unittest.TestCase):
    """A stopped build can never supply a checked object."""

    class Stopped(Exception):
        pass

    rss = "Resident memory is unavailable or above the guard threshold."

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name) / "Example.lean"
        self.source.write_text("source")
        self.obj = self.source.with_suffix(".olean")
        self.obj.write_text("discard")
        self.guard = SimpleNamespace(Stopped=self.Stopped, RSS_MB=9536, supervise=Mock())
        self.base = SimpleNamespace(guard=self.guard)

    def test_discard_before_guarded_rebuild(self):
        def run(cmd, fd):
            self.assertEqual((cmd, fd), (["lean"], 3))
            if self.guard.supervise.call_count == 1:
                raise self.Stopped(self.rss)
            self.assertFalse(self.obj.exists())
            self.assertEqual(self.source.read_text(), "source")
            return 0

        self.guard.supervise.side_effect = run
        with patch.object(audit, "peak_mib", return_value=100), patch("builtins.print"):
            self.assertEqual(audit.compile_guarded(self.base, 3, self.source, ["lean"]), 0)
        self.assertEqual(self.guard.supervise.call_count, 2)

    def test_fail_closed(self):
        driver = self.source.with_name("CheckObservable.lean")
        driver.with_suffix(".olean").write_text("discard")
        for peak, message, source in [(9536, self.rss, self.source), (0, self.rss, self.source),
                                      (100, "Another Lean or Lake job is active.", self.source),
                                      (100, self.rss, driver), (100, self.rss, self.source.with_name("NoObject.lean"))]:
            self.guard.supervise.reset_mock()
            self.guard.supervise.side_effect = self.Stopped(message)
            with patch.object(audit, "peak_mib", return_value=peak), self.assertRaises(self.Stopped):
                audit.compile_guarded(self.base, 3, source, ["lean"])
            self.guard.supervise.assert_called_once()

    def test_second_stop_is_fatal(self):
        self.guard.supervise.side_effect = self.Stopped(self.rss)
        with patch.object(audit, "peak_mib", return_value=100), patch("builtins.print"), self.assertRaises(self.Stopped):
            audit.compile_guarded(self.base, 3, self.source, ["lean"])
        self.assertEqual(self.guard.supervise.call_count, 2)
        self.assertFalse(self.obj.exists())


class ObservableInventory(unittest.TestCase):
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
                for n in (audit.ENTRY, audit.SPACE, audit.ACTION, audit.EDGE, audit.ENDS, audit.FORTH, audit.SELF, audit.SQUARE,
                          audit.LIVE, audit.DIAG, audit.GRAPH, audit.COMPARE, audit.SHIFT, audit.RESOLVE)}

    def test_independent_shifted_inverse(self):
        for name in (audit.LIVE, audit.NS + "HOEigen", audit.DIAG, audit.PROBE):
            scopes = self.scopes()
            scopes[audit.RESOLVE].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Shifted inverse"):
                audit.observable_route(scopes)
        scopes = self.scopes()
        scopes[audit.SHIFT].add(audit.NS + "ho_law")
        with self.assertRaisesRegex(ValueError, "Shift definition"):
            audit.observable_route(scopes)

    def test_three_independent_tests(self):
        for stage in (audit.SPACE, audit.ACTION, audit.SELF, audit.SQUARE, audit.LIVE, audit.GRAPH):
            scopes = self.scopes()
            scopes[stage].add(audit.PROBE)
            with self.subTest(stage=stage), self.assertRaisesRegex(ValueError, "assumed the probe"):
                audit.observable_route(scopes)
        for name in (audit.SPACE, audit.ACTION, audit.GRAPH, audit.LIVE):
            scopes = self.scopes()
            scopes[audit.DIAG].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Probe assumed"):
                audit.observable_route(scopes)
        for name in (audit.DIAG, audit.GRAPH, audit.LIVE):
            scopes = self.scopes()
            scopes[audit.COMPARE].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "three tests"):
                audit.observable_route(scopes)

    def test_predecessor(self):
        self.assertEqual(audit.files()[:114], audit.prelude())
        self.assertEqual(self.summary["ht_summary_sha256"], audit.HT_LEDGER)

    def test_increment_from_the_previous_theorem(self):
        prior = {row[0]: row for row in json.loads(read_kernel(audit.ht.SAVED))[0]}
        earlier = audit.lock.closure(prior, audit.ht.ENTRY)
        local = set(audit.declarations(audit.files()))
        shared = earlier & audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(all(self.data[n] == prior[n] for n in shared))

        def added(name):
            return audit.lock.closure(self.data, name) - earlier - local

        for name in (audit.SPACE, audit.ACTION, audit.ENDS, audit.FORTH, audit.SELF,
                     audit.SQUARE, audit.RESOLVE):
            self.assertEqual(added(name), set(), name)
        scalar = {audit.NS + "packet_commute"}
        probe = {audit.NS + n for n in ("NormAt", "PrimeProbe", "probe_dot", "prime_probe_value")}
        self.assertEqual(added(audit.LIVE), scalar)
        self.assertEqual(added(audit.DIAG), probe)
        self.assertEqual(added(audit.ENTRY), scalar | probe)

    def test_missing_comparison(self):
        for name in (audit.SPACE, audit.ACTION, audit.EDGE, audit.INPUT, audit.RESPONSE,
                     audit.SELF, audit.SQUARE, audit.LIVE, audit.ht.MISSED, audit.ht.EXCLUDE):
            scopes = self.scopes()
            scopes[audit.ENTRY].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Missing observable"):
                audit.observable_route(scopes)

    def test_original_action_and_edge(self):
        for stage, name in ((audit.ACTION, audit.ht.ACTION), (audit.ACTION, audit.SPACE),
                            (audit.EDGE, audit.NS + "HTEdge")):
            scopes = self.scopes()
            scopes[stage].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Missing"):
                audit.observable_route(scopes)

    def test_original_readings(self):
        for name in ("HOSeen", "HTRead"):
            scopes = self.scopes()
            scopes[audit.SPACE].remove(audit.NS + name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "readings"):
                audit.observable_route(scopes)

    def test_forward_comparison_uses_the_old_relation(self):
        for name in (audit.ENDS, audit.INPUT, audit.RESPONSE, audit.NS + "ho_forward"):
            scopes = self.scopes()
            scopes[audit.FORTH].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "two ends"):
                audit.observable_route(scopes)
        scopes = self.scopes()
        scopes[audit.ENDS].add(audit.EDGE)
        with self.assertRaisesRegex(ValueError, "arbitrary relation"):
            audit.observable_route(scopes)
        for name in (audit.ENDS, audit.FORTH):
            scopes = self.scopes()
            scopes[name].add(audit.ACTION)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "restricted action"):
                audit.observable_route(scopes)

    def test_space_definition_does_not_assume_the_conclusion(self):
        for name in (audit.ACTION, audit.SELF, audit.SQUARE, audit.LIVE):
            scopes = self.scopes()
            scopes[audit.SPACE].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Space assumes"):
                audit.observable_route(scopes)

    def test_independent_of_modes(self):
        for stage in (audit.SPACE, audit.ACTION, audit.EDGE, audit.SELF, audit.SQUARE):
            for name in ("GraphNull", "HPMode", "HTEigen", "Critical", "incidence_line"):
                scopes = self.scopes()
                scopes[stage].add(audit.NS + name)
                with self.subTest(stage=stage, name=name), self.assertRaisesRegex(ValueError, "mode"):
                    audit.observable_route(scopes)

    def test_construction_precedes_coordinates_and_spectrum(self):
        for stage in (audit.SPACE, audit.ACTION, audit.EDGE):
            for name in ("HORep", "HORsp", "ho_law", "ho_make", "ho_input", "ho_response"):
                scopes = self.scopes()
                scopes[stage].add(audit.NS + name)
                with self.subTest(stage=stage, name=name), self.assertRaisesRegex(ValueError, "coordinate"):
                    audit.observable_route(scopes)
        for stage in (audit.SPACE, audit.ACTION, audit.EDGE, audit.SELF, audit.SQUARE):
            for name in ("HOEigen", "ho_eigen", "ho_roots", "HOShift", "ho_resolve"):
                scopes = self.scopes()
                scopes[stage].add(audit.NS + name)
                with self.subTest(stage=stage, name=name), self.assertRaisesRegex(ValueError, "spectral"):
                    audit.observable_route(scopes)

    def test_no_trace_or_zeta_input(self):
        for stage in (audit.SPACE, audit.SELF, audit.SQUARE, audit.ENTRY):
            for name in ("ProbeTrace", "incidence_trace_return", "residual_zero", "zeta_return"):
                scopes = self.scopes()
                scopes[stage].add(audit.NS + name)
                with self.subTest(stage=stage, name=name), self.assertRaisesRegex(ValueError, "trace"):
                    audit.observable_route(scopes)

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
        self.data[audit.SQUARE][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_input_supplier(self):
        self.data[audit.INPUT][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
