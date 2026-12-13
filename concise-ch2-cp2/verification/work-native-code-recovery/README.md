# Recovering arithmetic from the relational state

[The paper note](relational-datum.md) gives the construction in ordinary
mathematical language. [The entry point](NativeCodeSolution.lean) imports
the recovery proofs and the two tests of the selection proposal. This
directory extends the [previous independent snapshot](../work-native-profile-comparison/README.md).
All counts below are local to this batch.

## The two routes back

* [KernelEdges](NativeCodeKernel.lean) recognizes the constant row, its
  value, and incidence from the cubic graph when values are points.
  [RealizesKernel.unique](NativeCodeBootstrap.lean) forces the same
  incidence and first unit for any two compatible realizations.
* [MeasuredEdges](NativeCodeMeasure.lean) compares compact spread to
  diagonal quadrance. [ByQuadrance](NativeCodeLabels.lean) compares
  compact quadrance to diagonal spread. An injective common renaming of
  the two outputs preserves both tests. [drawn_return](NativeCodeReadback.lean)
  obtains actual readings on every finitely drawn pair. Here finite
  means constructed by finite expressions, with no bound on the number
  of possible expressions.
* [Readback](NativeCodeReadback.lean) checks the rebuilt grid, arithmetic,
  true inverse, natural powers, Boolean operations, pairing, both kernel
  graphs and both signs of the metric including their domains.
  [transfer_three](NativeCodeTransfer.lean) carries all local conditions
  through pointwise equivalence of the incidence tests. It transports
  each code and limit witness and uses no equality of predicates.
  [all_returns](NativeCodeIteration.lean) identifies the exact obstruction
  to arbitrary finite mixtures of the two reconstructions.
* [kernel_certificate and measure_certificate](NativeCodeSolution.lean)
  take an observed table. For fixed marks, compatibility with some
  geometry is equivalent to a supported report on the decoded relation
  together with reproduction of the observations. The measurement result
  requires the diagonals and also returns three-term definiteness.
  [Recovered](NativeCodeBootstrap.lean) includes the inputs, original
  membership, checker book, arithmetic, idempotents, inverse laws and
  signed metric laws.

## Symmetry and selection

[Whole](NativeCodeWhole.lean) distinguishes exact return, completeness
up to presentation and invariance of a rule. [The finite motion](NativeCodeEvolution.lean)
computes the successor from the table and the specified direction rule.
[The boundary results](NativeCodeBoundary.lean) record its full four-step
fiber and the separate infinite example. The latter admits infinitely
many distinguishable rows, a unique origin and a central order-four rule,
yet fails the geometric moves for every pair of marks.

In an existing joint geometry the full pairing test selects
[two inverse phase motions](NativeCodeSelection.lean).
[Reversal](NativeCodeReversal.lean) proves that both lose their direction
under incidence relabelling. [Faithful](NativeCodeFaithful.lean) compares
full pairing rows, incidence rows and stability of point equality.
The motion under the pairing test and the example on nine sites use
different structures. No equality of their symmetry groups is assumed.

## Finite arithmetic and sequences

[CommonPoint](NativeCodePlane.lean) matches all finitely drawn points
between any two marked geometries satisfying the joint conditions,
uniquely up to equal incidence rows. [The signed readings](NativeCodePlaneMetric.lean)
agree under this correspondence. No inclusion of infinite profile
tables enters this comparison. [FiniteAgreement](NativeCodeReport.lean)
bundles these results.

[Code arithmetic](NativeCodeCompute.lean) uses integer cross-product
tests and a terminating search over Gaussian rational codes. It gives
literally equal output codes across geometries. The zero default of
`cinv` is a convention for total code evaluation. The geometric
`Inverse` is multiplication to the unit and holds only off zero.
[Samples](NativeCodeSamples.lean) computes eight fields including the
inverse of the path denominator. [Quick](NativeCodeQuick.lean) allows
new codes for the same values when testing rapidity.
[PathCodes](NativeCodePath.lean) follows from a synchronized rapid path.
The converse currently uses `Uniform`, simultaneous realization of a
code stream. Transfer of the speed test and the existence of a limit
for a matched stream do not show equality of limit profiles.

## Returning the recovery proofs

[Report](NativeCodeReport.lean) extends the earlier conclusions.
[Expanded](NativeCodeSolution.lean) attaches the report and all finite
depths of its preservation argument. The first twenty readings stay
unchanged. On the fixed initial table there is one inhabited supported
interpretation up to pointwise equivalence. At each certificate the
old script is replayed with the enlarged meaning. Its input omits the
new location. The output yields the report and justifications.
The converse reads the joint conditions from the returned stage-zero
evidence. This is a semantic enrichment. It does not encode Lean's
kernel or prove the soundness of the proof checker from its own output.

## Reproducing the checks

Run in this directory with the recorded Lean compiler and predecessor
artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The [theorem index](theorems.json) records 486 explicit theorems including
86 private proofs. The [ownership inventory](core-owners.json) includes
992 declarations from 58 mathematical sources, of which 611 are theorem
constants after elaboration. All 992 have empty axiom lists. The native
entry point imports neither Mathlib nor Drk. Earlier modules contain
global theorems using Lean axioms. The [dependency audit](boundary.json)
excludes those proofs from these results.

Both [kernel runs](kernel-replay.json) start from empty environments
at trust level zero. The 15 geometric roots require 1,005 declarations
and 32 additional recursors. The 400 public roots together require
3,037 declarations and 69 additional recursors, covering all private
source theorems. The strict rebuild repeats compilation of these 58
sources in a fresh directory against pinned earlier artifacts and
compares both generated inventories with the recorded data.

Eight named roots in the boundary report dispense with the built-in
operations listed there. These include the kernel decoder, measurement
criterion and phase classification. The full graph still uses Lean
inductive types, natural-number indexing, Boolean computation, integer
arithmetic in the concrete examples and the earlier finite checker.
The [scope report](foundation-progress.json) lists the open claims.
