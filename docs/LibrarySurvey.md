# Library Survey

This paper should separate reusable geometry from paper-specific fixed-point
law formalization.

## Upstream-Candidate Layer

These are definitions and theorems that may eventually belong in mathlib or a
mathlib-adjacent geometry library:

- Hermitian positive kernels.
- Reproducing kernel Hilbert space vocabulary.
- Unit ball models in finite-dimensional complex inner product spaces.
- Bergman kernels and Bergman metrics.
- Kähler potentials induced by positive kernels.
- Complex hyperbolic ball model geometry.

Current local starting files:

- `../Drk/Upstream/Geometry/HermitianKernel.lean`
- `../Drk/Upstream/Geometry/BergmanKernel.lean`
- `../Drk/Upstream/Geometry/KahlerPotential.lean`
- `../Drk/Upstream/Analysis/Complex/UnitBall.lean`

Near-term upstream agenda:

1. Extend Hermitian positive kernels with reusable operations and Gram-matrix
   lemmas.
2. Treat Bergman kernels first as Hermitian positive kernels with positive
   diagonal, then add concrete ball formulas once the needed analytic
   prerequisites are identified.
3. Treat Kähler potentials as the logarithmic potentials induced by positive
   kernels before attempting a full Kähler metric/manifold API.
4. Specialize the general ball model to finite-dimensional complex hyperbolic
   space only after the reusable kernel and potential vocabulary is stable.

Current Lean coverage:

- `HermitianKernel` includes zero, addition, nonnegative real scaling,
  rank-one kernels, constant-one kernels, Gram quadratic forms, pullbacks,
  diagonal positivity, and normalization accessors.
- The Hermitian-kernel operation layer now records diagonal formulas for sums
  and nonnegative-real scalar multiples, strict-positive-diagonal preservation
  under adding positive kernels and positive scaling, and pullback preservation
  of base-point normalization.
- Rank-one Hermitian kernels now expose their diagonal norm-square formula and
  the strict-positive-diagonal theorem for nonvanishing feature maps.
- `ComplexCoordinateSpace` now carries the standard coordinate Hermitian
  pairing `complexCoordinateHermitian`, and the complex ball exposes
  `complexBallHermitian` with conjugate-symmetry and ball-center zero lemmas.
- `ComplexEuclideanSpace` and `ComplexEuclideanOpenUnitBall` now wrap
  mathlib's `EuclideanSpace Complex (Fin n)` for the `ell^2` ball model; the
  associated Hermitian pairing has conjugate symmetry, center zero lemmas,
  diagonal real part `‖z‖^2`, and nonzero diagonal denominator
  `1 - <z,z>` on the open ball.
- The closed-form complex-ball power-law kernel now exposes Hermitian symmetry
  through `complexBallBergmanPowerLawKernel_hermitian`, its pulled-back version,
  and the resulting `ClosedFormBergmanPowerLawData.kernel_hermitian` theorem.
  It also exports center normalization through `ClosedFormBergmanPowerLawData.center`
  and the corresponding model/reproduction kernel unit lemmas.
- A parallel Euclidean closed-form power-law package is available through
  `complexEuclideanBallBergmanPowerLawKernel` and
  `ClosedFormEuclideanBergmanPowerLawData`, reusing the norm-compatible
  Euclidean ball and exporting Hermitian, center-normalization, and diagonal
  denominator/kernel nonzero facts.
- `BergmanKernel` wraps Hermitian positive kernels with strictly positive
  diagonal, exposes normalized logarithmic potentials, and now has a canonical
  pullback operation preserving strict diagonal positivity and normalization.
- `BergmanKernel` also lifts the reusable Hermitian-kernel operations to
  Bergman kernels: pointwise sums and positive nonnegative-real scalar
  multiples remain Bergman kernels, with diagonal-real formulas exposed for
  future potential and metric calculations.
- `KahlerPotential` includes zero, pullback, Bergman-kernel logarithmic
  potentials, and a reusable `DiffersByConstant` relation with reflexive,
  symmetric, transitive, add-constant, and pullback lemmas. Its
  `InducesMetric` wrapper now requires concrete metric-tensor witness data
  instead of being a vacuous proposition, and `InducedMetricData.ofMetricTensor`
  retains the supplied tensor while projecting to the compatibility wrapper.
- Kähler induced-metric data now transports directly: lightweight metric
  tensors pull back along maps, concrete `InducedMetricData` reuses the same
  tensor across potentials differing by constants, and both transports project
  to the `InducesMetric` wrapper.  Constant-shift transport is also exposed at
  data level through `InducedMetricData.addConst`,
  `InducedMetricData.addConst_metricTensor`,
  `InducedMetricData.addConst_metricAt`,
  `InducesMetric.addConstData`, and
  `InducesMetric.addConstData_metricTensor`.  The same data-level pattern now
  covers general constant-difference and pullback transport through
  `InducesMetric.ofDiffersByConstantData`, `InducesMetric.pullbackData`, and
  `InducedMetricData.pullback_metricAt`.
- Positive scalar multiplication of a Bergman kernel is now connected to the
  Kähler-potential layer: `fromBergmanKernel_nnrealSMul` identifies the induced
  potential with an additive constant shift, and
  `fromBergmanKernel_nnrealSMul_differsByConstant` packages the invariant
  relation.

## Mathlib Coverage

Mathlib already provides substantial foundations:

- Complex numbers and complex analysis.
- Inner product spaces and Hermitian matrices.
- General manifolds and some complex-manifold/holomorphic-function APIs.
- Metric balls and normed-space topology.
- Upper-half-plane hyperbolic metric.

Mathlib does not currently appear to provide a ready-made Bergman kernel API or
a full Kähler manifold/metric API suitable for this paper.

## Physlib

Physlib is worth tracking, especially for physics-facing abstractions, but it
should not be added as a dependency until we identify a concrete reusable module
needed by this paper.

## Paper-Specific Layer

These notions should stay under `Drk.Papers.NoFreeParameters` unless they
generalize cleanly:

- Exact fixed point reproduction.
- Non-projective exactness.
- Scalar-only obstruction.
- Unified normalization.
- Single-channel exterior absorption.
- The fixed-point-law theorem ladder.

## Working Rule

When adding a concept, first ask:

1. Is it a general mathematical object independent of this paper?
2. Can it be named and stated in a way that would make sense in mathlib?
3. Does the paper-specific theorem need only an instance or hypothesis of it?

If yes, put it in `Drk.Upstream`. Otherwise keep it in
`Drk.Papers.NoFreeParameters`.
