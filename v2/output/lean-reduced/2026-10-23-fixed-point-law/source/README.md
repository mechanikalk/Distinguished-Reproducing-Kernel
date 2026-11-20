# Lean support for the Compact-Dual Realization paper

This is a reduced, separate copy of the Lean sources supporting
*A Compact-Dual Realization of the Distinguished Reproducing Kernel*, from the
working tree on October 23, 2026. The original research tree is unchanged.
The retained theorem declarations and their hypotheses determine the scope of
the formal results. This package does not claim that all of the manuscript's
analytic calculations have been formalized.

The reduction keeps the paper's selected declarations and the local imports
needed to elaborate them. Research modules and checks outside that dependency
closure are removed from this copy. Copy-local import/umbrella reductions and
the dedicated check module are documented in the surrounding reduction
records. The copied proofs are not replaced by new assumptions. Treat the
packaged source and manifest as the reproducible input; further edits require a
new provenance record.

## Pinned environment

- Lean: `leanprover/lean4:v4.29.1`.
- mathlib: `5e932f97dd25535344f80f9dd8da3aab83df0fe6` (`v4.29.1`).
- Remaining dependencies: the exact revisions in `lake-manifest.json`.
- Prerequisites: Python 3, Git, and elan/Lean. The copied audit runner uses
  `fcntl`, so its current implementation targets macOS/Linux.

## Reproduce from a clean source copy

Run from this directory with no project-local `.lake/build` artifacts:

```sh
python3 scripts/verify_sources.py
lake exe cache get
python3 scripts/check_paper.py --fresh --jobs 4
```

The manifest check verifies the source files, exact paper check list, and
local import closure. The cache command obtains the pinned external dependencies
and their matching compiled caches. Keep `lake-manifest.json` unchanged; do not run `lake update`.
The audit command builds `checks.PaperChecks` and every required local import. It
counts the checked-in `#print axioms` requests, requires exactly that many
compiler reports, and accepts only `Classical.choice`, `Quot.sound`, and
`propext`. Missing reports, warnings, `sorryAx`, and other axiom dependencies
fail the audit. Do not set `LEAN_PATH` or `LEAN_SRC_PATH` to another project
checkout's build directory.

`--fresh` recompiles the check module. A **clean source copy without its own
`.lake/build`** is what additionally guarantees fresh compilation of all
project-local imports. After that first build, ordinary incremental reruns can
reuse the reduced package's own build artifacts:

```sh
python3 scripts/check_paper.py --jobs 4
```

The runner writes `.lake/check-audit/last-run.json` and
`.lake/check-audit/lake-build.log`. These record the actual execution result;
this README by itself is not evidence of a successful build.

## Optional local reuse of pinned external packages

For an offline build on the same machine, copy or filesystem-clone the
existing pinned `.lake/packages` directory into this package's `.lake/`
directory. Verify that its Git revisions match `lake-manifest.json`. On macOS
APFS, `cp -cR` can clone those package files without immediately duplicating
their storage. This reuse replaces the dependency-fetch step above.

Reuse **only the third-party packages**. Do not copy the original project's
`.lake/build`, `.lake/check-audit`, or entire `.lake` directory, and do not
symlink this package's build directory to the original project. Independent
package-cache copies also prevent hash/trace updates from touching the
original dependency cache. External dependency artifacts are reused, while
the reduced package's project-local modules are compiled in its own build
directory.

## Coverage

The copy has 54 local `Drk` modules, a focused `Drk.lean` entry point, and one
check module. Four aggregate imports cover 38 audited declaration roots from
twenty modules.
`paper-claims.json` maps them to the manuscript and identifies calculations
proved analytically in the paper rather than by these Lean declarations.

In particular, the label Hamiltonian is formalized with one event as unit time,
`H = (pi/2) i Q`; the paper uses `h_Q = i Q` with event parameter `pi/2`.
The full section Hamiltonian spectrum and Bergman operator domain are analytic
calculations in the manuscript. The compact rank-ten section space, its Gram
structure, and its unitary return have retained Lean support.

The exact metric, curvature, volume and Lebesgue pairing formulas and the
coherent-overlap plot are also manuscript calculations. The directional
kernel phase coefficient has its retained Lean endpoint.

A second pass traced the compiled types and proof terms of the same 38 roots,
then removed unused declarations and imports. Each of the 54 retained project
modules contributes to that proof dependency graph. The remaining source also
keeps the local instances and small simplification helpers needed to elaborate
the original tactic scripts. Structures are preserved whole, with their
original fields. The first three passes preserve theorem statements and proof
bodies; the fourth consolidates duplicate helpers and redirects their uses.

A third pass reduced the entry point to four aggregate imports and replaced
five broad tactic imports with one specific tactic import. At that stage all 38 paper roots
and all 437 declarations remained.

A fourth pass shares four repeated calculations, leaving 433 declarations
and 5,304 lines in 54 project modules. The 38 paper theorem statements remain
unchanged. Its audit records distinguish relocated helpers and rewritten
proof references from the unchanged statements and definitions.

The surrounding `audit/` records explain the declaration-level reduction.
This is a verified dependency slice for the selected paper results, rather
than a claim that no shorter equivalent proof could be written.
