# Native hyperbolic series and convergence

Four modules derive the inverse-cubic expansion and its convergence over the constructed Gaussian-rational field. They retain the existing native hyperbolic kernel and the proved ball domain.

- `NativeHyperbolicSeries`: positive triangular coefficients, native Pascal identification, exact finite identity and exact kernel remainder.
- `NativeHyperbolicRemainderBounds`: squared-norm bound `q^n * 9*(n+2)^4 / norm((1-t)^3)`.
- `NativeRationalBinomialBound`: a finite degree-six Pascal lower bound, without infinite analysis.
- `NativeHyperbolicConvergence`: rational epsilon convergence, with one cutoff valid for every later index. The cutoff comes from rational ceiling and the proved inverse-square bound.

`native_ball_error_small` proves convergence to the actual native kernel for any two ball points. The metric expression is the existing squared complex modulus. No Mathlib, completeness, positive-semidefinite kernel premise, or supplied convergence theorem is imported. The constructed carrier and the ball hypotheses remain explicit.

`summary.json` binds the selected strict builds, source snapshots, artifacts and direct imports. `HyperbolicSeriesAxioms.lean` inventories every compiled-owned declaration and its builtin axiom set. This bounded inventory does not claim a fresh full dependency graph or complete import-sidecar audit. Failed attempts remain in `builds`.
