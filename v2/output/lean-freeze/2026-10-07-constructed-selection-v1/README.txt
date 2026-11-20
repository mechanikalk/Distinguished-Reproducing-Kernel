DRK constructed-selection source freeze, version 1 (2026-10-07)

This archive freezes the exact current source tree associated with
checks/fixed-input-presentation-transport-verification.json. Its 254 recorded
SHA-256 inputs, including the make-check log, all matched at snapshot time.
The saved successful run checked 115 check files and 1,272 theorem dependency
reports, built 3,182 jobs, and passed all four exact-calculation suites.
These are dependency reports, not a count of new theorems. The allowed Lean
axioms are Classical.choice, Quot.sound and propext; no custom axiom or sorryAx
was accepted by the audited reports.

Scope
-----
The formal result selects complex dimension two within the implemented
intrinsic-pair reproductive construction family, with the compact/noncompact
signed models retained. It includes the explicit CH2/CP2 successor and its
calculated presentation covariance. Universal classification of every abstract
DRK realization remains open. In arbitrary dimension, transport of the
intrinsic pair moves both vectors; fixedness of an anchor packet alone does
not force its second displacement to be fixed. See the theorem signatures,
docs/formalization-policy.md, and the recorded verification scope.

What is frozen
--------------
source/ contains all active Drk Lean files and Drk.lean; all checks/*.lean and
*.lean.inc; Python scripts; Makefile; Lean/Lake configuration and pinned
lake-manifest.json; formalization policy; the latest verification JSON and log;
all frozen imported source assets and provenance required by make sources;
and the saved exact-calculation result JSON files. Published source assets are
copied unchanged. No original source files were modified to create this freeze.

The source tree includes uncommitted and untracked development. The repository
base is bb5c9d5d278dae0e79f0bfaca04f42f06534498c; this archive is NOT represented
as a committed Git revision. provenance.json records the pre-freeze working
tree status, every copied source hash, and dependency revisions.

All nine installed Lake dependency revisions matched lake-manifest.json and
had clean tracked trees at snapshot time. In particular mathlib is pinned to
5e932f97dd25535344f80f9dd8da3aab83df0fe6. Third-party dependency repositories,
Lean executables, .olean files and .lake build caches are NOT included.
This is a reproducible source freeze with pinned dependencies, not an offline
or binary cached-build package. Rechecking requires a compatible host and
access to the pinned Lean/Lake dependencies (or existing local copies).

Restore and verify in a new directory
------------------------------------
1. Verify source.tar.gz using source.tar.gz.sha256 beside the archive:
     shasum -a 256 -c source.tar.gz.sha256
2. Extract into an empty destination:
     mkdir recovered-selection
     tar -xzf source.tar.gz -C recovered-selection
3. Enter recovered-selection/2026-10-07-constructed-selection-v1 and check
   every archived payload file:
     shasum -a 256 -c SHA256SUMS
4. Enter source/. With elan/Lake installed, use the exact version in
   lean-toolchain (leanprover/lean4:v4.29.1). Keep lake-manifest.json unchanged.
   Fetch/build the pinned packages through Lake. A mathlib cache can optionally
   be retrieved with `lake exe cache get`. Do not replace the manifest with an
   unconstrained dependency update.
5. Recheck source intake and the full development:
     PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check
   Python scripts used by make check require Python 3 with standard-library
   support (no third-party Python package requirement).
6. Verify that all dependency Git revisions still match lake-manifest.json
   and that tracked dependency sources are clean. The recorded exact revisions
   are also listed in provenance.json.

The archive payload manifest excludes SHA256SUMS itself. The separately
supplied archive hash and archive-verification.json certify the archive and
its members. Current source snapshots and recorded build results are distinct:
this freeze reused the recorded successful build after verifying every saved
input hash; it did not rerun a fresh full build in an extracted directory.
