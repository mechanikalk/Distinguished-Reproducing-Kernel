"""Offline controls for finite family comparisons, their inherited suppliers and the shared guard."""
import json
import re
import sys
import unittest
from contextlib import nullcontext
from types import SimpleNamespace
from unittest.mock import patch

import check_family as audit

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 331)
        self.assertEqual(sources, audit.hb.files())
        with patch.object(audit, "HB_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed scale reference"):
                audit.prelude()
        with patch.object(audit.ha, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed scale sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.hb.ENTRY, audit.ha.ENTRY, audit.hz.ENTRY, audit.hy.ENTRY, audit.hx.ENTRY, audit.hw.ENTRY, audit.hv.ENTRY, audit.hr.ENTRY, audit.hq.ENTRY, audit.hn.ENTRY, audit.hm.ENTRY, audit.hk.ENTRY, audit.hj.ENTRY, audit.hj.PROBE_TRACE,
                     audit.ho.LIVE, audit.ho.ht.DOMAIN, audit.ho.hp.ENTRY):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.NS + "hc_aux", audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HCRead.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HCRead", script)
        self.assertIn("Corrupted hc_return proof rejected", script)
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
                    "HOReturn", "HJReturn", "HKReturn", "HMReturn", "HNReturn", "HQReturn", "HRSide", "HRReturn", "HVFound", "HVReturn", "HWRoot", "HWReturn", "HXPower", "HXReturn", "HYPower", "HYReturn", "HZMass", "HZReturn", "HARead", "HAReturn", "HBExample"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HBReturn"})


class QueueControls(unittest.TestCase):
    """Test queueing and disposable compiler outputs without running Lean."""

    def test_exclusive_worker_and_release(self):
        guard = SimpleNamespace(LOCK="shared-lock", Stopped=RuntimeError)
        base = SimpleNamespace(guard=guard, BUILD=audit.ROOT)
        old = audit.os.environ.get("LEAN_PATH")
        cwd = audit.Path.cwd()
        with (patch.object(guard, "exclusive", create=True,
                           side_effect=[RuntimeError("Another guarded process is active."), 37,
                                        RuntimeError("Cannot monitor.")]) as take,
              patch.object(audit.os, "close") as close, patch.object(audit.time, "sleep") as pause):
            with self.assertRaisesRegex(ValueError, "compiler failed"):
                with audit.guarded(base, audit.HERE) as fd:
                    self.assertEqual(fd, 37)
                    self.assertEqual(audit.Path.cwd(), audit.HERE)
                    self.assertEqual(audit.os.environ["LEAN_PATH"].split(audit.os.pathsep),
                                     [str(audit.HERE), str(audit.ROOT)])
                    raise ValueError("compiler failed")
            with self.assertRaisesRegex(RuntimeError, "Cannot monitor"):
                with audit.guarded(base, audit.HERE):
                    self.fail("Unmonitored worker started")
            self.assertEqual([x.args for x in take.call_args_list], [(guard.LOCK,)] * 3)
            close.assert_called_once_with(37)
            pause.assert_called_once_with(0.25)
        self.assertEqual(audit.Path.cwd(), cwd)
        self.assertEqual(audit.os.environ.get("LEAN_PATH"), old)

    def test_repeated_exit_snapshots(self):
        lost = "Resident memory is unavailable or above the guard threshold."
        with audit.TemporaryDirectory() as temp:
            for stop, peak, obj, name, failures, attempts in (
                    (lost, 900, True, "HCRead", 2, 3),
                    (lost, 900, True, "HCRead", 4, 4),
                    (lost, 9536, True, "HCRead", 1, 1),
                    (lost, 0, True, "HCRead", 1, 1),
                    (lost, 900, False, "HCRead", 1, 1),
                    (lost, 900, True, "CheckFamily", 1, 1),
                    ("Another job", 900, True, "HCRead", 1, 1)):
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

    def test_recheck_weights_before_copying(self):
        base = SimpleNamespace(BUDGET=9536)
        with (patch.object(audit, "setup", return_value=(base, {})),
              patch.object(audit, "fingerprints", side_effect=[{"x": "before"}, {"x": "after"}]),
              patch.object(audit.Path, "mkdir"),
              patch.object(audit, "TemporaryDirectory", return_value=nullcontext(str(audit.HERE))),
              patch.object(audit, "guarded", return_value=nullcontext(3)),
              patch.object(audit.shutil, "copyfile") as copy,
              patch("builtins.print"), self.assertRaisesRegex(ValueError, "changed while waiting")):
            audit.run([audit.HERE / "HCRead.lean"], False)
        copy.assert_not_called()

    def test_failed_sources_are_never_reused(self):
        # A failed compiler can still leave an object. Only a successful
        # independent compile may enter the incremental cache.
        with audit.TemporaryDirectory() as temp:
            base = SimpleNamespace(BUDGET=9536, COMPILER="test", FLAGS=[], LEAN="test",
                                   digest=lambda p: audit.sha(p.read_bytes()),
                                   guard=SimpleNamespace(command=lambda exe, args: args))
            root = audit.Path(temp)
            sources = [root / (name + ".lean") for name in ("HCFailed", "HCChild", "HCGood")]
            for source in sources:
                source.write_text("import HCFailed\n" if source == sources[1] else "")
            seen = []

            def compile_source(base, fd, source, cmd):
                seen.append(source.stem)
                source.with_suffix(".olean").write_bytes(b"test")
                return 1 if source.stem == "HCFailed" else 0

            cache = root / "cache"
            with (patch.object(audit, "CACHE", cache),
                  patch.object(audit, "setup", return_value=(base, {})),
                  patch.object(audit, "fingerprints", return_value={}),
                  patch.object(audit, "guarded", return_value=nullcontext(3)),
                  patch.object(audit, "compile_source", side_effect=compile_source),
                  patch.object(audit, "declarations", return_value={}), patch("builtins.print")):
                with self.assertRaisesRegex(ValueError, "Failed or skipped: HCChild, HCFailed"):
                    audit.run(sources, False)
                self.assertEqual(seen, ["HCFailed", "HCGood"])
                self.assertEqual({p.name for p in cache.iterdir()}, {"HCGood.olean", "HCGood.json"})
                seen.clear()
                with self.assertRaisesRegex(ValueError, "Failed HCFailed.lean"):
                    audit.run(sources, True)
                self.assertEqual(seen, ["HCFailed"])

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
            audit.run([audit.HERE / "HCRead.lean"], False)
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


class FamilyInventory(unittest.TestCase):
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
        self.assertEqual(sources[:331], audit.prelude())
        self.assertEqual(self.summary["hb_summary_sha256"], audit.HB_LEDGER)
        local = set(audit.declarations(sources)) - {audit.MODEL}
        entry = audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(local <= entry)
        self.assertEqual(len(local), 63)
        remaining = entry - local
        for folder in (audit.hb.SAVED, audit.ha.SAVED, audit.hz.SAVED, audit.hy.SAVED, audit.hx.SAVED, audit.hw.SAVED, audit.hv.SAVED, audit.hr.SAVED, audit.hq.SAVED, audit.hn.SAVED, audit.hm.SAVED, audit.hk.SAVED, audit.hj.SAVED, audit.ho.SAVED,
                       audit.ho.ht.SAVED, audit.ho.hp.SAVED, audit.ho.hp.incidence.SAVED):
            older = {r[0] for r in json.loads(read_kernel(folder))[0]}
            self.assertFalse(local & older)
            if folder == audit.hb.SAVED:
                self.assertEqual(len(remaining & older), 4078)
                self.assertNotIn(audit.hb.ENTRY, entry)
                self.assertEqual({n.split(".")[-1] for n in remaining - older}, {
                    "HZCut", "HZCycle", "HZFurther", "HZMass", "HZProject", "HZQuiet", "hz_add",
                    "hz_adjoint", "hz_build", "hz_cancel", "hz_cycle", "hz_difference", "hz_eigen",
                    "hz_further", "hz_gap", "hz_generate", "hz_inside", "hz_mass", "hz_next",
                    "hz_orbit", "hz_project", "hz_remove", "hz_retain", "hz_rows", "hz_silent",
                    "hz_single", "hz_split", "hz_stable", "hz_three", "hz_unique"})
            remaining -= older
        self.assertEqual(remaining, set())
        self.assertIn("hp-scale/HBReturn.lean", self.summary["sources"])
        modules = [p for p in sources if p.parent == audit.HERE]
        names = {p.stem for p in modules}
        self.assertEqual({d for p in modules for d in audit.imports(p)} - names, {"HBReturn"})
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
        expected = contract(self.data)
        self.assertEqual(len(expected), 64)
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
        for name in (audit.MODEL, audit.hb.MODEL, audit.ha.MODEL, audit.hz.MODEL, audit.hy.MODEL, audit.hx.MODEL, audit.hw.MODEL, audit.hv.MODEL, audit.hr.MODEL, audit.hq.MODEL, audit.hn.MODEL, audit.hm.MODEL, audit.hk.MODEL, audit.hj.MODEL, audit.ho.MODEL, audit.FIELD):
            scopes[audit.ENTRY].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Model used"):
                audit.family_route(scopes)
            scopes[audit.ENTRY].remove(name)

    def test_family_and_slot_mutations(self):
        expected = contract(self.data)
        for filename, before, after in (
            ("HCRead.lean", "IndexSum Q o I F ∧ HYChoose", "IndexSum Q o I F ∨ HYChoose"),
            ("HCRead.lean", "SameRow Q g h → g = h", "SameRow Q g h → g = g"),
            ("HCRead.lean", "→ HMSame Q e o F B U Y", "→ HMSame Q e o F B U N"),
            ("HCSum.lean", "N Y → HZQuiet Q e o F R N S Y →", "N Y → HZQuiet Q e o F R N S U →"),
            ("HCSum.lean", "D₀ h x ∧ HBLine Q e o F R N h B x ∧ HTPair", "D₀ e x ∧ HBLine Q e o F R N h B x ∧ HTPair"),
            ("HCSum.lean", "∧ ∀ Y, HTValid Q e Y →", "∧ ∀ Y, HMCore Q e o F R N Y →"),
            ("HCGram.lean", "HBGram Q e o F R N h x y t", "HBGram Q e o F R N h x x t"),
            ("HCLink.lean", "∀ h, S h → ∀ x y c, HCAt", "∀ h, h = e → ∀ x y c, HCAt"),
            ("HCLink.lean", "N' U' h y →", "N' U' h x →"),
            ("HCLink.lean", "N' h) c →", "N' h) e →"),
            ("HCLink.lean", "HCSpan Q e o F' R' N' S U' ∧", "HMCore Q e o F' R' N' U' ∧"),
            ("HCBridge.lean", "I' U' V') ∧", "I' U' U') ∧"),
            ("HCBridge.lean", "F' U' V' y → SameRow Q x y", "F' U' U' y → SameRow Q x y"),
            ("HCBridge.lean", "HOAction Q e o F R U V →", "HOAction Q e o F R V U →"),
            ("HCCarry.lean", "∃ U', Z₀ U U') ∧", "∃ U', Z₀ N U') ∧"),
            ("HCCarry.lean", "Z₀ Y Y' → ∀ x y", "Z₀ U Y' → ∀ x y"),
            ("HCCarry.lean", "F' U' Y' y → SameRow", "F' U' U' y → SameRow"),
            ("HCCarry.lean", "U' V' ∧ Z₀ V V'", "U' V' ∧ Z₀ U V'"),
            ("HCFamily.lean", "↔ HCSum Q e o F R N G", "→ HCSum Q e o F R N G"),
            ("HCFamily.lean", "HMTest Q e o F R (HCSpan", "HMAction Q e o F R (HCSpan"),
            ("HCFamily.lean", "U' U' x", "U' U' o"),
            ("HCExample.lean", "¬ HCSpan Q e o H'", "HCSpan Q e o H'"),
            ("HCExample.lean", "¬ HCFull Q e o H'", "HCFull Q e o H'"),
            ("HCExample.lean", "N' S a b", "N' S b a"),
        ):
            path = audit.HERE / filename
            read = audit.Path.read_text
            original = read(path)
            self.assertEqual(original.count(before), 1)
            revised = original.replace(before, after)
            with patch.object(audit.Path, "read_text", lambda p: revised if p == path else read(p)):
                self.assertNotEqual(expected, contract(self.data))

    def test_every_comparison_path(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + name]
                scope.remove(audit.qualified(supplier))
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing comparison"):
                    audit.family_route(scopes)
                scope.add(audit.qualified(supplier))

    def test_premature_or_external_comparisons(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, dependency, reason in (
                *((name, n, "Dependent comparison") for name, names in audit.SEPARATE.items() for n in names),
                ("hc_return", "trace_zero", "distinct-axis"),
                ("hc_return", "incidence_line", "External identification"),
                ("hc_return", "zeta_axis", "External identification")):
            scope = scopes[audit.NS + name]
            added = audit.qualified(dependency)
            self.assertNotIn(added, scope)
            scope.add(added)
            with self.subTest(name=name, dependency=dependency), self.assertRaisesRegex(ValueError, reason):
                audit.family_route(scopes)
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
