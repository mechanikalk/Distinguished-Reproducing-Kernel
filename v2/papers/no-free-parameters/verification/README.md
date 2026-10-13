# Joint-test verification

The current global index is [candidate-tests.json](candidate-tests.json), with
its readable [acceptance and elimination table](../lean.md#global-acceptance-and-elimination-tests).
It separates actual acceptance witnesses, closed constructor exclusions,
conditional applications, reusable inheritance lemmas, and component controls.
One contradictory subset is enough to eliminate the same candidate; other
component successes cannot reverse that verdict.

Run `make candidate-tests` to build the Lean development, audit its registered
theorems and verify the ledger's evidence links and reviewed source hashes.
`make check` includes the same target. The Python ledger checker verifies
provenance and reporting consistency; the mathematics is checked by Lean.
This index is not an exhaustive classification of all geometries, and its
test groups do not add axioms to the datum. Older trial diagnostics below
retain their original, narrower evidence status.

The ball trial is defined in [joint-test.md](../joint-test.md). Trial B fails
DRK as constructed because its domain and normalized pairing were independently
supplied. This status is a construction-audit finding, not an inference from
the arithmetic probes or a Lean proof of C3. It applies in every tested
dimension and does not by itself exclude any geometry.

The scalar moment checks do not test C2 for an actual DRK closure action.
The saved results distinguish those successful ordinary calculations from
the construction's failure of joint generation.

- `python3 scripts/check_ball_family.py` recomputes the saved exact-arithmetic
  results and requires equality with `ball-family-results.json`. It uses only
  the Python standard library. `--write` explicitly refreshes the snapshot.
- `make matrices` checks [the matrix examples](../matrix-examples.md) against
  `matrix-examples-results.json`: nine matrices, 45 Jacobians and 225 ordered
  kernel pairs in complex dimensions 1, 2 and 3. This is exact geometric
  covariance, with no Hilbert measure or DRK realization asserted.
- `lake build` checks the boundary and radial analysis modules against pinned
  mathlib v4.29.1, revision `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
- `lake env lean -DwarningAsError=true checks/SelectionChecks.lean` checks
  concrete n=2/n=3 instances and prints dependencies of the principal new results.
- `lake env lean -DwarningAsError=true checks/ExhaustionChecks.lean` checks
  the response-only C7 model and a transverse-response exclusion, and audits
  five new conditional theorems. The full `make check` includes these reports.

Finite probes cover dimensions 1–5, 461 monomial moments through total degree
5, five complex Hermitian metric determinants, and five pair-invariance tests.
The metric determinant is computed by elimination over exact Gaussian
rationals. Moments are computed by polynomial integration after a simplex
coordinate change, independently of the predicted kernel coefficients.

The general boundary and radial statements are proved in Lean. The complex
Hessian, polar-coordinate reduction, full Bergman reproduction theorem, and
whole-state realization are not claimed to be Lean-verified by these tests.
The additional C7 module proves conditional dimension selection, explicitly
assuming exhaustion, complex-line rank one, and the response count. It does
not derive C7 or the real-to-complex absorber bridge.

The new modules use standard mathlib foundations; axiom reports may include
`propext`, `Classical.choice`, and `Quot.sound`. No custom axiom, `sorryAx`,
or dimension-selection premise is permitted. The original structural DRK
lemmas still have no axiom dependencies.
