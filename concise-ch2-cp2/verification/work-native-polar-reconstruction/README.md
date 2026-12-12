# Recovering the compact chart from joint conditions

**The chart is now a conclusion of the recognition test.** The [previous construction](../work-native-intrinsic-incidence/README.md) required the recovered relation to admit some finite-dimensional complex chart. [Recognition](NativePolarRecognition.lean) proves that the new conditions on points, drawings and sequences suffice to construct such a chart. The converse proves necessity for the previous class of solutions.

The input to [Recognizes](NativePolarLanguage.lean) consists of two consecutive operations `k j : X → X → X`. Each is a complete function on pairs of points. For a given choice of initial register contents, [self_return](NativePolarFoundations.lean#L60) proves the following equivalence.

* The two outputs pass the joint conditions.
* There is a run with a unique incidence relation, fixed Boolean report, initial pair of signs and point history. At each instant the recovered operations satisfy the point, arithmetic and metric laws. The state returns in exactly four steps. At any instant either sign may be used for each of the next two observations, recovering the same incidence and continuing the same point history.

The [history definition](NativePolarHistory.lean) retains the calibration conditions at the initial frame. The substantial new implications are reconstruction of the chart, uniqueness, and the laws and renewed recognition at **every** instant. The fixed report is an assignment of truth values. The moving frame has period four. The [return theorem](NativePolarReturn.lean) also starts with a relation alone and characterizes when some pair of observations can recover it.

## Which constraints act together

1. Extract incidence from constant rows of the first operation, with a reflection on the negative branch. Require a fixed assignment of the earlier 40 rules agreeing with the three shape readings. These conditions exclude a rectangle of incidences with two distinct rows and two distinct columns.
2. Seek one pair of axes and an imaginary mark satisfying the [pencil conditions](NativePolarPencils.lean), [finite drawing rules](NativePolarFinite.lean), [projection and cancellation tests](NativePolarDenominators.lean) and [limit conditions](NativePolarLanguage.lean). The finite rules include existence of sums and products of drawn points, nonzero positive numerals and a conjugated square root of minus one. Projection gives inverses of nonzero drawn points.
3. Require both full outputs to agree with the signed area construction in this frame and its turn. The test quantifies over both signs. [Examples](NativePolarSelection.lean) realize all four sign pairs. The negative operation uses the full algebraic chart with a zero value for the reciprocal at a pole. Recovery from observations restricted to the open ball remains open.

The [codes](NativePolarCodes.lean) use two integer numerators and a positive denominator. [Strict comparison](NativePolarCodeBounds.lean) uses integer products. The [geometric tolerance](NativePolarTolerance.lean) asks for a complementary squared norm that fills the gap between a squared distance and a bound. This can include the boundary. Passing to a larger bound recovers strict comparison, which suffices for convergence. The conditions require existence and uniqueness of limits of coded drawings, density on one axis and preservation of addition, multiplication and conjugation at limits. They quantify over infinite sequences.

[Axis reconstruction](NativePolarAxis.lean) obtains scalar labels by limits. [Intercepts](NativePolarIntercepts.lean) and [saturation](NativePolarSaturation.lean) use the grid and rectangle exclusion to recover the whole incidence relation. [Reconstruction](NativePolarReconstruction.lean) gives a bijective chart. [Rigidity](NativePolarRigidity.lean) leaves exactly [two conjugate imaginary marks](NativePolarOrientation.lean) for the ordered frame. Either mark fixes the chart pointwise.

A [deletion example](NativePolarLimitControl.lean) removes one unordered incident pair. All Gaussian-rational incidences, the shape readings, the isolated origin and four directional checks survive, yet no chart in the earlier class realizes the result. This rules out that particular weakening. It leaves open which smaller collection of limit conditions suffices.

## What the run recovers

* [Translations](NativePolarTranslations.lean) give a unique abelian point group without a choice of frame. The [turn and reflection](NativePolarOperators.lean) are determined by the frame.
* [Axis arithmetic](NativePolarArithmetic.lean) gives unique values for addition, subtraction, negation, multiplication, natural powers and conjugation, together with the two truth tables for AND and OR.
* [Metric laws](NativePolarMetric.lean) give a unique pairing, anisotropy, and a unique two-sided multiplicative inverse precisely off zero on the axis. Signed quadrance and point-line spread exist when the product of the two diagonal values is nonzero. They sum to one. In the compact chart zero quadrance detects equality and zero spread detects incidence.
* [Selection](NativePolarSelection.lean) proves that a return in the constructed complex family occurs exactly in dimension two. The four-family comparison uses this test for complex candidates and the earlier compact convolution tests with arbitrary common samplers for the real, quaternionic and octonionic candidates. Its unique survivor is complex dimension two. The separate comparison with the signed family retains its admission predicate.
* [The prepared solution](NativePolarSolution.lean) realizes the [30 earlier interpreted claims](../work-native-incidence-calculus/claims.json) at each instant with 67 added registers covering the table, three closures and 30 deletion tasks. Projecting away those registers gives the unique history for the original contents. The new foundational laws are Lean theorems about each state. Encoding those proofs inside the archive is still open.

## Scope and verification

The [remaining assumptions](foundation-progress.json) include the choice of rules, their interpretation, the joint geometric and limit criteria and the signed area rule. Mere nonemptiness has yet to imply those conditions. Lean natural and integer arithmetic is used for syntax and certificates. The proof constructs the chart using the earlier Gaussian Cauchy completion.

Run in this directory with the recorded Lean 4.29.1 toolchain.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
python3 -B check_theorems.py
python3 -B check_polar.py
```

The [checkpoint](checkpoint.json) binds 46 mathematical modules and [five source reviews](reviews) to their build records. The rebuild starts with an empty directory for these modules, reuses pinned predecessor artifacts and repeats the [Lean audit](PolarAxioms.lean). The [theorem index](theorems.json) covers 283 explicit theorems including 47 private ones, with 29 reporting no axioms. The [full inventory](core-owners.json) covers 880 declarations including generated entries, 643 classified as theorems. Of the 880, 275 have no axiom dependencies.

The audit checks 23 definitions and the types of five central theorems for axiom dependencies and specified model references. It checks 24 proof paths against 23 earlier results and applies eight further exclusions to 22 paths including `self_return`. The archive proof deliberately reuses the earlier interpretation. The audited imports contain no Mathlib or Drk. The main proofs use `propext`, `Classical.choice` and `Quot.sound`. No owned axioms or admissions are permitted. The [exact sample checks](check_polar.py) exercise the finite codes, strict boundaries and polar chords.
