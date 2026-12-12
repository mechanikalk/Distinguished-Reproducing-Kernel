#!/usr/bin/env python3
"""Fast unit tests for the Lean audit runner; no Lean invocation is required."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import tempfile
import unittest
from unittest.mock import patch

import lean_check_runner as runner


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FREE = "'Example.free' does not depend on any axioms"
DEPENDENT = "'Example.classical' depends on axioms: [propext, Classical.choice]"


def compiler_trace(messages=(FREE,), **updates):
    trace = {
        "schemaVersion": runner.TRACE_SCHEMA,
        "synthetic": False,
        "depHash": "0123456789abcdef",
        "outputs": {"o": ["fedcba9876543210.olean"]},
        "log": [{"level": "trace", "message": ".> lean checks/Example.lean"}]
        + [{"level": "info", "message": message} for message in messages],
    }
    trace.update(updates)
    return trace


class OutputAuditTests(unittest.TestCase):
    def test_free_report(self):
        self.assertEqual(runner.audit_output(FREE, 1, ALLOWED), [])

    def test_multiple_and_multiline_reports(self):
        output = (
            "checks/Example.lean:4:0: " + FREE + "\n"
            "'Example.classical' depends on axioms:\n"
            "[Classical.choice,\n propext, Quot.sound]\n"
            "'Example.other' depends on axioms: [propext]\n"
        )
        self.assertEqual(runner.audit_output(output, 3, ALLOWED), sorted(ALLOWED))

    def test_empty_axiom_list(self):
        self.assertEqual(runner.audit_output("'Example.x' depends on axioms: []", 1, ALLOWED), [])

    def test_unexpected_axiom_is_rejected(self):
        with self.assertRaises(runner.AuditError):
            runner.audit_output("'Example.x' depends on axioms: [TrustMe]", 1, ALLOWED)

    def test_sorry_is_rejected_even_if_allowlisted_or_outside_report(self):
        for output in (
            "'Example.x' depends on axioms: [sorryAx]",
            FREE + "\nsorryAx",
        ):
            with self.subTest(output=output), self.assertRaises(runner.AuditError):
                runner.audit_output(output, 1, ALLOWED | {"sorryAx"})

    def test_report_count_must_match_and_be_positive(self):
        for output, expected in ((FREE, 0), (FREE, -1), (FREE, 2), (FREE + "\n" + FREE, 1), ("", 1)):
            with self.subTest(output=output, expected=expected), self.assertRaises(runner.AuditError):
                runner.audit_output(output, expected, ALLOWED)


class TemporaryRootTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="lean-audit-unit-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def write(self, relative, contents="fixture"):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)
        return path

    def write_trace(self, trace, relative="example.trace"):
        return self.write(relative, json.dumps(trace))


class TraceAuditTests(TemporaryRootTests):
    def test_info_messages_are_audited(self):
        trace = compiler_trace((FREE, DEPENDENT))
        self.assertEqual(runner.audit_trace(self.write_trace(trace), 2, ALLOWED),
                         ["Classical.choice", "propext"])

    def test_command_trace_cannot_supply_a_report(self):
        trace = compiler_trace((), log=[{"level": "trace", "message": FREE}])
        with self.assertRaises(runner.AuditError):
            runner.audit_trace(self.write_trace(trace), 1, ALLOWED)

    def test_missing_and_invalid_json_are_rejected(self):
        paths = [self.root / "missing.trace", self.write("invalid.trace", "{broken json")]
        for path in paths:
            with self.subTest(path=path), self.assertRaises(runner.AuditError):
                runner.audit_trace(path, 1, ALLOWED)

    def test_malformed_trace_structure_is_rejected(self):
        traces = [
            [], None, compiler_trace(depHash=None), compiler_trace(outputs={}),
            compiler_trace(outputs=[]), compiler_trace(log=None), compiler_trace(log={}),
            compiler_trace(log=[None]), compiler_trace(log=[{}]),
            compiler_trace(log=[{"level": "info", "message": 7}]),
        ]
        missing_log = compiler_trace()
        del missing_log["log"]
        traces.append(missing_log)
        for trace in traces:
            with self.subTest(trace=trace), self.assertRaises(runner.AuditError):
                runner.audit_trace(self.write_trace(trace), 1, ALLOWED)

    def test_synthetic_and_unknown_schema_are_rejected(self):
        for update in ({"synthetic": True}, {"synthetic": None},
                       {"schemaVersion": "future-schema"}, {"schemaVersion": None}):
            with self.subTest(update=update), self.assertRaises(runner.AuditError):
                runner.audit_trace(self.write_trace(compiler_trace(**update)), 1, ALLOWED)

    def test_warning_error_and_unknown_message_levels_are_rejected(self):
        for level in ("warning", "error", "unknown", None):
            trace = compiler_trace(log=[{"level": level, "message": FREE}])
            with self.subTest(level=level), self.assertRaises(runner.AuditError):
                runner.audit_trace(self.write_trace(trace), 1, ALLOWED)

    def test_current_policy_is_applied_to_existing_trace(self):
        path = self.write_trace(compiler_trace((DEPENDENT,)))
        runner.audit_trace(path, 1, ALLOWED)
        with self.assertRaises(runner.AuditError):
            runner.audit_trace(path, 1, {"propext"})


class InvalidationAndLockTests(TemporaryRootTests):
    def test_valid_nested_module_name(self):
        self.assertEqual(runner.module_name("checks/nested/Example_2.lean"),
                         "checks.nested.Example_2")

    def test_traversal_and_nonmodule_paths_are_rejected_before_deletion(self):
        sentinel = self.write("outside.olean")
        for path in ("../outside.lean", "checks/../../outside.lean", "checks/../outside.lean",
                     "/checks/Example.lean", "checks.lean", "other/Example.lean",
                     "checks/Example.txt", "checks/Bad-Name.lean", "checks/1Example.lean",
                     "checks/Example.lean/../../outside.lean", "checks/Example\\name.lean"):
            with self.subTest(path=path), self.assertRaises(runner.AuditError):
                runner.invalidate(self.root, path)
        self.assertEqual(sentinel.read_text(), "fixture")

    def test_invalidation_only_removes_selected_check_artifacts(self):
        base = ".lake/build/lib/lean/"
        selected = "checks/nested/Selected"
        removed = [self.write(base + selected + suffix)
                   for suffix in (".trace", ".olean", ".olean.hash")]
        kept = [self.write(base + stem + suffix)
                for stem in ("checks/nested/Other", "Drk/Dependency")
                for suffix in (".trace", ".olean", ".olean.hash")]
        kept += [self.write(base + selected + ".ilean"),
                 self.write("checks/nested/Selected.lean"),
                 self.write(".lake/build/ir/checks/nested/Selected.c")]
        runner.invalidate(self.root, "checks/nested/Selected.lean")
        self.assertTrue(all(not path.exists() for path in removed))
        self.assertTrue(all(path.read_text() == "fixture" for path in kept))
        runner.invalidate(self.root, "checks/nested/Selected.lean")

    def test_lock_collision_and_release(self):
        directory = self.root / "audit"
        with runner.audit_lock(directory):
            with self.assertRaisesRegex(runner.AuditError, "Another Lean check audit"):
                with runner.audit_lock(directory):
                    self.fail("A second lock unexpectedly succeeded")
        with runner.audit_lock(directory):
            pass

    def test_lock_is_released_after_exception(self):
        directory = self.root / "audit"
        with self.assertRaisesRegex(RuntimeError, "fixture failure"):
            with runner.audit_lock(directory):
                raise RuntimeError("fixture failure")
        with runner.audit_lock(directory):
            pass

    def test_cached_policy_failure_is_reported_and_invalidated(self):
        check = "checks/Example.lean"
        self.write(check, "-- The compiler is mocked for this unit test.\n")
        trace_path = self.write_trace(compiler_trace((DEPENDENT,)),
                                      ".lake/build/lib/lean/checks/Example.trace")
        olean = self.write(".lake/build/lib/lean/checks/Example.olean")
        with patch.object(runner, "build"), redirect_stdout(StringIO()):
            with self.assertRaises(runner.AuditError):
                runner.run(self.root, [(check, 1)], {"propext"})
        report = json.loads((self.root / ".lake/check-audit/last-run.json").read_text())
        self.assertEqual(report["status"], "failed")
        self.assertFalse(trace_path.exists())
        self.assertFalse(olean.exists())


if __name__ == "__main__":
    unittest.main()
