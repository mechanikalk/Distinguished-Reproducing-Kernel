# Incremental Lean checks

Run `make check` as before. The Lean library is built first, then each registered
check is built as a Lake module. Unchanged checks reuse their compiled artifacts;
every saved axiom report is still parsed and checked against the current expected
count and the `propext`, `Classical.choice`, `Quot.sound` allowlist. `sorryAx`,
compiler warnings, missing reports, and unsupported trace formats fail the audit.

## Commands

```sh
make check                      # Incremental Lean audit plus existing diagnostics
make lean                       # Library build and incremental Lean audit only
make check-fresh                 # Recompile every registered check, then diagnostics
make lean-fresh                  # Recompile checks without numerical diagnostics
python3 scripts/check_lean_axioms.py checks/BoundaryInvariantLineChecks.lean
python3 scripts/check_lean_axioms.py --fresh checks/BoundaryInvariantLineChecks.lean
python3 scripts/check_lean_axioms.py --list
make checker-tests              # Test the checker and its cache invalidation
```

The direct Python command builds the selected checks' dependencies itself.
It only accepts paths in the existing registry; it does not quietly add or
remove coverage. The default suite audits every registered check using its
recorded expected declaration-report count.

## Invalidation and audit

`CheckSuite` in `lakefile.lean` registers `checks/*.lean` as modules without
adding them to the default library target. Lake tracks the check source,
transitive imports, Lean toolchain identity, and effective compiler options.
The runner uses `--rehash`, so it recomputes input/artifact hashes instead of
trusting saved `.hash` sidecars. Editing a dependency invalidates checks that
import it transitively; unrelated checks can remain cached. Broad umbrella
imports naturally invalidate more checks.

After a successful build the runner reads each check's native Lake `.trace`
compiler log. The current parser, count, and axiom policy run on every invocation,
including cache hits. A change to those audit rules therefore cannot reuse a
previous pass/fail verdict. Malformed or synthetic traces are rejected. An
invalid report also invalidates that check's artifacts for its next run.

The runner disables Lake's offline artifact cache with `LAKE_ARTIFACT_CACHE=false`;
this prevents restoring a compiled check without its compiler messages.
`--fresh` removes only selected check traces and compiled check outputs, leaving
imported library artifacts intact. `lake clean` is unnecessary for a fresh audit.

Build output and the latest structured audit result are saved to ignored paths:

- `.lake/check-audit/lake-build.log`
- `.lake/check-audit/last-run.json`

The result distinguishes `checked` from `cached`, records the current report
counts, and records failure instead of leaving an earlier success as the latest
result. A checkout-local lock prevents simultaneous audit invocations. Avoid
editing sources or running competing builds while an audit is running.
The first run populates the cache and still pays the compilation cost. If it is
interrupted, the next run can reuse checks that already finished successfully;
their saved reports are audited again before that run can pass.

## Parallelism and limits

The default is four Lake worker threads, configurable with
`DRK_LEAN_CHECK_JOBS` or `--jobs`. Each check compiler uses one Lean thread
(`-j1`). Lake's runtime can temporarily grow its worker pool, so this setting
is not a strict subprocess cap. Larger values may increase memory contention;
the previous four-process limit has not been replaced by a claimed speedup.

This has the same trusted-local-cache model as normal Lake builds. It is not
protection against deliberately forged compiler binaries or trace files.
If future check metaprograms read external files or environment-dependent data,
declare those dependencies to Lake (for example with `extraDepTargets`) or use
an explicitly uncached check. Existing check files do not use such direct IO.
The source- and publication-integrity checks and all mathematical diagnostics
remain part of `make check`.

## Checker regression tests

`make checker-tests` runs fast Python tests and real Lake integration tests in
isolated temporary projects using the installed toolchain. The latter
cover cache reuse, transitive source changes (including preserved timestamps),
compiler-option changes, replaced imported artifacts with stale hash sidecars,
fresh compilation, and rejection of unexpected axioms, `sorryAx`, changed report
counts, and damaged saved reports. They need no mathlib download and do not
modify the repository's proof sources or build artifacts.

The [setup verification](../checks/incremental-checking-verification.json)
records the initial full audit, the cached repeat, artifact comparisons, and
checker regression-test results.
