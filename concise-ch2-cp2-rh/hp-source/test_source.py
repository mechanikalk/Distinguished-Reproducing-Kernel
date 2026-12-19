"""Offline controls for boundary proofs, their inherited suppliers and the shared guard."""
import json
import re
import sys
import unittest
from contextlib import nullcontext
from itertools import product
from math import prod
from types import SimpleNamespace
from unittest.mock import patch

import check_source as audit
import test_return

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class BoundaryExperiments(unittest.TestCase):
    """Integer coordinates for controls only. No output feeds Lean."""

    def test_two_experiments_against_the_independent_walk(self):
        move = test_return.FiniteReturn.pass_once
        walk = test_return.test_join.test_prime.PrimeEndpoints.walk
        for length in range(5):
            for ns in product((2, 5, 13), repeat=length):
                for z in (0, 1, -3, -7, 2j, 3-4j):
                    # The unit trials give the readings scaled by q.
                    y, _ = move(ns, -z, 1, 0)
                    x, h = move(ns, -z, 0, 1)
                    trace = walk(z, ns)
                    self.assertEqual(y + h, trace)
                    # Starting at (0,q) gives unscaled (x,h) at the join.
                    for c in (0, 1, trace, trace - 1, trace + 1j):
                        qy, qj = move(ns, -z, x, h-c)
                        self.assertEqual((qy, qj) == (0, -prod(ns)), c == trace)
                    if length == 0:
                        self.assertEqual((x, h, trace), (0, 1, 2))

    def test_position_alone_and_the_sign(self):
        move = test_return.FiniteReturn.pass_once
        ns = (2, 2)
        x, h = move(ns, 3, 0, 1)
        self.assertEqual((x, h), (0, -2))
        q = (1 + 1j)**2
        for c in range(-10, 11):
            qy, qj = move(ns, 3, x, h-c)
            self.assertEqual(qy, 0)
            self.assertEqual(qj / q == -q.conjugate(), c == -4)
            self.assertEqual(qj / q == -q, c == 0)
            self.assertEqual(qj / q == q.conjugate(), c == 0)

    def test_same_endpoint_distinct_orders(self):
        move = test_return.FiniteReturn.pass_once
        for ns, expected in (((2, 5, 13, 5), 0), ((2, 5, 5, 13), 168)):
            y, _ = move(ns, 7, 1, 0)
            x, h = move(ns, 7, 0, 1)
            self.assertEqual(y + h, expected)
            for c in (0, 168):
                self.assertEqual(move(ns, 7, x, h-c) == (0, -prod(ns)), c == expected)


    @staticmethod
    def closed(ns, z):
        # Record the prefix-cleared positions before every edge. The first
        # pass has an extra common factor q in the actual trial.
        move = test_return.FiniteReturn.pass_once
        trace = test_return.test_join.test_prime.PrimeEndpoints.walk(z, ns)
        first, second = [], []
        x, h = 0, 1
        for n in ns:
            first.append(x)
            x, h = move([n], -z, x, h)
        v = x
        h -= trace
        for n in ns:
            second.append(x)
            x, h = move([n], -z, x, h)
        return trace, v, first, second

    @staticmethod
    def pairing(ns, left, right):
        # Multiply the mixed pairing by the endpoint norm so every
        # summand stays integral. Omit the repeated terminal position.
        area = prod(ns)
        prefix, total = 1, 0
        for n, a, b, c, d in zip(ns, left[2], right[2], left[3], right[3], strict=True):
            total += (area // prefix) * (area * a * b.conjugate() + c * d.conjugate())
            prefix *= n
        return total

    def test_mixed_readings(self):
        # Exploratory comparison of two shifts. Complex values are small
        # Gaussian integers. The check uses exact equality, no tolerance.
        shifts = (0, -3, -7, 2j, 3-4j)
        for m in range(1, 4):
            for ns in product((2, 5, 13), repeat=m):
                runs = {z: self.closed(ns, z) for z in shifts}
                for z, w in product(shifts, repeat=2):
                    tz, vz, *_ = runs[z]
                    tw, vw, *_ = runs[w]
                    left = tz * vw.conjugate() - vz * tw.conjugate()
                    right = (z - w.conjugate()) * self.pairing(ns, runs[z], runs[w])
                    self.assertEqual(prod(ns) * left, right)

    def test_same_shift_and_rotations(self):
        for m in range(1, 5):
            for ns in product((2, 5, 13), repeat=m):
                for z in range(-18, 1):
                    run = self.closed(ns, z)
                    trace, v = run[:2]
                    # Differentiate the two polynomial updates, once for
                    # each initial slot. No limits or numerical differences.
                    u, h, x, g = 1, 0, 0, 1
                    du, dh, dx, dg = 0, 0, 0, 0
                    for n in ns:
                        dh, dg = dh + z*du + u, dg + z*dx + x
                        du, dx = n*du + dh, n*dx + dg
                        h, g = h + z*u, g + z*x
                        u, x = n*u + h, n*x + g
                    slope = du + dg
                    self.assertEqual(slope, sum(self.closed(ns[i:] + ns[:i], z)[1]
                                                for i in range(m)))
                    norm = self.pairing(ns, run, run)
                    self.assertGreater(norm, 0)
                    self.assertEqual(prod(ns) * (slope * v - trace * dx), norm)
                    if trace == 0:
                        self.assertNotEqual(slope, 0)


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 209)
        self.assertEqual(sources, audit.hn.files())
        with patch.object(audit, "HN_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed finite converse reference"):
                audit.prelude()
        with patch.object(audit.hn, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed finite converse sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.hn.ENTRY, audit.hm.ENTRY, audit.hk.ENTRY, audit.hj.ENTRY, audit.hj.PROBE_TRACE,
                     audit.ho.LIVE, audit.ho.ht.DOMAIN, audit.ho.hp.ENTRY):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.NS + "hq_aux", audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HQRead.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HQRead", script)
        self.assertIn("Corrupted hq_return proof rejected", script)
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
        for dep in ("Mathlib", "Init", "Lean", "Std", "RHProbeWalk", "HOEigen", "HTReturn",
                    "HOReturn", "HJReturn", "HKReturn", "HMReturn", "HNFamily"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HNReturn"})


class QueueControls(unittest.TestCase):
    """Test queueing and disposable compiler outputs without running Lean."""

    def test_repeated_exit_snapshots(self):
        lost = "Resident memory is unavailable or above the guard threshold."
        with audit.TemporaryDirectory() as temp:
            for stop, peak, obj, name, failures, attempts in (
                    (lost, 900, True, "HQRead", 2, 3),
                    (lost, 900, True, "HQRead", 4, 4),
                    (lost, 9536, True, "HQRead", 1, 1),
                    (lost, 0, True, "HQRead", 1, 1),
                    (lost, 900, False, "HQRead", 1, 1),
                    (lost, 900, True, "CheckSource", 1, 1),
                    ("Another job", 900, True, "HQRead", 1, 1)):
                with (self.subTest(peak=peak, name=name, stop=stop, failures=failures),
                      audit.TemporaryDirectory(dir=temp) as stage, patch("builtins.print"),
                      patch.object(audit.ho, "peak_mib", return_value=peak)):
                    source = audit.Path(stage) / (name + ".lean")
                    source.write_text("test")
                    out = source.with_suffix(".olean")
                    calls = []

                    def supervise(cmd, fd):
                        self.assertEqual(source.read_text(), "test")
                        self.assertFalse(out.exists())
                        self.assertFalse(source.with_suffix(".ilean").exists())
                        calls.append((cmd, fd))
                        if len(calls) <= failures:
                            if obj:
                                out.write_text("failed")
                                source.with_suffix(".ilean").write_text("failed")
                            raise RuntimeError(stop)
                        out.write_text("success")
                        return 0

                    guard = SimpleNamespace(supervise=supervise, Stopped=RuntimeError, RSS_MB=9536)
                    base = SimpleNamespace(guard=guard)
                    if attempts > failures:
                        self.assertEqual(audit.compile_source(base, 3, source, "test"), 0)
                        self.assertEqual(out.read_text(), "success")
                    else:
                        with self.assertRaises(RuntimeError):
                            audit.compile_source(base, 3, source, "test")
                    self.assertEqual(calls, [("test", 3)] * attempts)

    def test_recheck_sources_before_copying(self):
        base = SimpleNamespace(BUDGET=9536)
        with (patch.object(audit, "setup", return_value=(base, {})),
              patch.object(audit, "fingerprints", side_effect=[{"x": "before"}, {"x": "after"}]),
              patch.object(audit.Path, "mkdir"),
              patch.object(audit, "TemporaryDirectory", return_value=nullcontext(str(audit.HERE))),
              patch.object(audit, "guarded", return_value=nullcontext(3)),
              patch.object(audit.shutil, "copyfile") as copy,
              patch("builtins.print"), self.assertRaisesRegex(ValueError, "changed while waiting")):
            audit.run([audit.HERE / "HQRead.lean"], False)
        copy.assert_not_called()

    def test_failed_sources_are_never_reused(self):
        # A failed compiler can still leave an object. Only a successful
        # independent compile may enter the incremental cache.
        with audit.TemporaryDirectory() as temp:
            base = SimpleNamespace(BUDGET=9536, COMPILER="test", FLAGS=[], LEAN="test",
                                   digest=lambda p: audit.sha(p.read_bytes()),
                                   guard=SimpleNamespace(command=lambda exe, args: args))
            root = audit.Path(temp)
            sources = [root / (name + ".lean") for name in ("HQFailed", "HQChild", "HQGood")]
            for source in sources:
                source.write_text("import HQFailed\n" if source == sources[1] else "")
            seen = []

            def compile_source(base, fd, source, cmd):
                seen.append(source.stem)
                source.with_suffix(".olean").write_bytes(b"test")
                return 1 if source.stem == "HQFailed" else 0

            cache = root / "cache"
            with (patch.object(audit, "CACHE", cache),
                  patch.object(audit, "setup", return_value=(base, {})),
                  patch.object(audit, "fingerprints", return_value={}),
                  patch.object(audit, "guarded", return_value=nullcontext(3)),
                  patch.object(audit, "compile_source", side_effect=compile_source),
                  patch.object(audit, "declarations", return_value={}), patch("builtins.print")):
                with self.assertRaisesRegex(ValueError, "Failed or skipped: HQChild, HQFailed"):
                    audit.run(sources, False)
                self.assertEqual(seen, ["HQFailed", "HQGood"])
                self.assertEqual({p.name for p in cache.iterdir()}, {"HQGood.olean", "HQGood.json"})
                seen.clear()
                with self.assertRaisesRegex(ValueError, "Failed HQFailed.lean"):
                    audit.run(sources, True)
                self.assertEqual(seen, ["HQFailed"])

    def test_long_wait_rechecks_archive(self):
        base = SimpleNamespace(BUDGET=9536)
        with (patch.object(audit, "setup", side_effect=[(base, {}), ValueError("changed archive")]),
              patch.object(audit, "fingerprints", return_value={}),
              patch.object(audit.Path, "mkdir"),
              patch.object(audit, "TemporaryDirectory", return_value=nullcontext(str(audit.HERE))),
              patch.object(audit, "guarded", return_value=nullcontext(3)),
              patch.object(audit.time, "monotonic", side_effect=[0, 900, 900]),
              patch.object(audit.shutil, "copyfile") as copy,
              patch("builtins.print"), self.assertRaisesRegex(ValueError, "changed archive")):
            audit.run([audit.HERE / "HQRead.lean"], False)
        copy.assert_not_called()


def contract(data):
    """Fingerprint all local types and the definitions inside their conclusions."""
    sources = audit.files()
    checked = {n: data[n][2] for n in audit.declarations(sources)}
    definitions = {}
    for source in sources:
        if source.parent == audit.HERE:
            for item in re.finditer(r"^(?:abbrev|def) (\w+)\b.*?(?=\n\n|\n#print)", source.read_text(), re.M | re.S):
                definitions[audit.NS + item[1]] = " ".join(item[0].split())
    if definitions.keys() != {n for n in checked if data[n][1] == "definition"}:
        raise ValueError("Incomplete definition coverage")
    return audit.sha(json.dumps([checked, definitions], sort_keys=True).encode())


class SourceInventory(unittest.TestCase):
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

    def test_increment_and_import_boundary(self):
        sources = audit.files()
        self.assertEqual(sources[:209], audit.prelude())
        self.assertEqual(self.summary["hn_summary_sha256"], audit.HN_LEDGER)
        local = set(audit.declarations(sources)) - {audit.MODEL}
        entry = audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(local <= entry)
        self.assertEqual(len(local), 32)
        remaining = entry - local
        for folder in (audit.hn.SAVED, audit.hm.SAVED, audit.hk.SAVED, audit.hj.SAVED, audit.ho.SAVED,
                       audit.ho.ht.SAVED, audit.ho.hp.SAVED, audit.ho.hp.incidence.SAVED):
            older = {r[0] for r in json.loads(read_kernel(folder))[0]}
            self.assertFalse(local & older)
            if folder == audit.hn.SAVED:
                self.assertEqual(len(remaining & older), 3763)
            remaining -= older
        self.assertEqual(remaining, {audit.NS + "double_column"})
        self.assertIn("RHDoublePass.lean", self.summary["sources"])
        modules = [p for p in sources if p.parent == audit.HERE]
        names = {p.stem for p in modules}
        self.assertEqual({d for p in modules for d in audit.imports(p)} - names, {"HNReturn"})
        original = audit.imports

        def unapproved(path):
            deps = original(path)
            return deps + ["HKReturn"] if path == modules[0] else deps

        with patch.object(audit, "imports", side_effect=unapproved):
            with self.assertRaisesRegex(ValueError, "import"):
                audit.files()

    def test_extra_condition_changes_contract(self):
        # A premise inside the conclusion can leave the input telescope and
        # the set of named components intact. Exercise the full type digest.
        expected = "2ac23070a5f55cb1dc7d2cdea7668235a0536131dc6854d72462369569309be6"
        self.assertEqual(contract(self.data), expected)
        row = self.data[audit.ENTRY]
        result = "∃ o K L,"
        self.assertIn(result, row[2])
        row[2] = row[2].replace(result, "(∀ x, Q x x) → " + result, 1)
        audit.lock.validate(self.data, self.args, audit.PUBLIC)
        audit.check_statements(self.data)
        self.assertNotEqual(contract(self.data), expected)

    def test_no_model_dependency(self):
        scopes = {n: audit.lock.closure(self.data, n)
                  for n in audit.declarations(audit.files())}
        for name in (audit.MODEL, audit.hn.MODEL, audit.hm.MODEL, audit.hk.MODEL, audit.hj.MODEL, audit.ho.MODEL, audit.FIELD):
            scopes[audit.ENTRY].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Model used"):
                audit.source_route(scopes)
            scopes[audit.ENTRY].remove(name)

    def test_every_comparison_path(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + name]
                scope.remove(audit.qualified(supplier))
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing comparison"):
                    audit.source_route(scopes)
                scope.add(audit.qualified(supplier))

    def test_premature_or_external_comparisons(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, dependency, reason in (
                ("hq_run", "Diagonal", "Construction assumes the column"),
                ("hq_twin", "Columns", "Construction assumes the column"),
                ("hq_stop", "ProbeTrace", "Premature spectral"),
                ("hq_value", "HQUnits", "Dependent comparison"),
                ("hq_pair", "HQRun", "Dependent comparison"),
                ("hq_blank", "HQEnd", "Dependent comparison"),
                ("hq_trace", "hn_diagonal", "Dependent comparison"),
                ("hq_return", "trace_zero", "distinct-axis"),
                ("hq_return", "incidence_line", "External identification"),
                ("hq_return", "zeta_axis", "External identification")):
            scope = scopes[audit.NS + name]
            added = audit.NS + dependency
            self.assertNotIn(added, scope)
            scope.add(added)
            with self.subTest(name=name, dependency=dependency), self.assertRaisesRegex(ValueError, reason):
                audit.source_route(scopes)
            scope.remove(added)

    def test_weakened_conclusions(self):
        for name, required in audit.STATEMENTS.items():
            row = self.data[audit.NS + name]
            body = row[3 if row[1] == "definition" else 4]
            old = list(body)
            for supplier in required:
                body.remove(audit.qualified(supplier))
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing public statement component"):
                    audit.check_statements(self.data)
                body[:] = old

    def test_all_three_model_suppliers(self):
        for name in (audit.ENTRY, audit.FIELD, audit.NS + "polar_recover"):
            self.assertIn(name, self.data[audit.MODEL][3])

    def helper(self):
        return next(n for n in audit.declarations(audit.files()) if n not in (audit.ENTRY, audit.MODEL))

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
        self.data[self.helper()][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_input_supplier(self):
        self.data[self.helper()][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
