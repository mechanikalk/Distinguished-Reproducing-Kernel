# How the projective readings recover arithmetic

## 1. Extract incidence from the whole table

Work on a carrier \(X\). The ternary proposition \(K(x,y,z)\) says that cell \((x,y)\) carries output \(z\). It can describe an incomplete or multivalued table. A constant row at \(v\) with output \(w\) has \(K(v,y,w)\) for every \(y\). Read incidence by

\[
 Q(x,y)\ \longleftrightarrow\ \exists z,w,\ K(x,y,z)\ \land\ \forall u,\ K(z,u,w).
\]

An origin has an empty incidence row. Two points are radial if they coincide or have no common incident point. A pencil comparison along \(k\) tests agreement of two incidence rows against every point radial to \(k\).

A [paired action](NativePairedActionsBase.lean) consists of two total, onto relations \(M,N\). Each preserves pencil comparisons and fixes the origin. Whenever \(M(x,u)\) and \(N(y,v)\), the entire output predicate at \((x,y)\) is the same as at \((u,v)\). The two index motions can differ. The earlier simultaneous transports apply the same motion to both indices. Neither notion identifies the table with its symmetry group.

The [frame](NativePairedActionsFrame.lean) asks for an origin \(o\), an axial incidence at \(e\), reciprocity there, a transverse mark \(f\), separation and observation on the marked axis, exchange and transport along the table, one slide, the axial orbit and interchangeability of paired actions. The exact ten fields are in the source. The [local proof](NativePairedActionsLocal.lean) recovers the preceding incidence and scalar structure. Independently, [motion_frame](NativePairedActionsUnmeasured.lean) proves all ten conditions from the earlier synchronized motion law.

## 2. Construct the scalar operations

The following equations describe the proved interpretation of the relational constructions. The definitions only search for witnesses.

* [ShiftBy](NativePairedActionsSlide.lean) takes a slide along \(f\) sending \(o\) to \(x\), and reads its image of \(y\). This gives \(x+y\). Solving \(y+z=x\) gives subtraction.
* [Move](NativePairedActionsMove.lean) uses the row side of a paired action sending \(e\) to \(a\). Its image of an axial \(x\) is \(ax\). [Apply](NativePairedActionsTest.lean) also sends every axial input to \(o\) when \(a=o\).
* [Frame.reciprocal](NativePairedActionsLaws.lean) gives the unique inverse of every nonzero axial point, with the unit in both product orders. It reverses the motion and the two compositions agree with the unit motion. On a full datum the [unit motion](NativePairedActionsIdentity.lean) is indistinguishability by incidence rows, equivalently equality of label rows or columns. No quotient axiom is required.
* [Raise](NativePairedActionsOperations.lean) starts at exponent \(o\) with value \(e\) and closes under sliding the exponent by \(e\) and applying the base multiplier. The exponent domain consists of marks attained by repeated unit steps. The proof of a unique value for each such mark uses the recovered anchor. No real or complex exponentiation is asserted.
* Idempotence \(x^2=x\) picks out exactly \(o,e\). The two gates are \(xy\) and \(x+y-xy\) on those points. Both truth tables are proved.

## 3. Measure two points

[Test](NativePairedActionsTest.lean) finds an axial \(a\) by comparing \(Q(x,u)\) with \(Q(a,t)\) for every motion sending \(e\) to \(t\) and \(y\) to \(u\). This is the projective pairing \(P(x,y)\). Its diagonal is zero exactly at the origin, by [Frame.anisotropy](NativePairedActionsLaws.lean). The measurement uses \(H(x,y)=1+P(x,y)\). For an axial value \(a\), testing \(P(e,a)\) reads the adjoint \(a^*\) under the recovered normalization.

The compact [Ratios](NativePairedActionsRatios.lean) construction computes the ordered operations

\[
 d=H(x,x)H(y,y),\qquad dr=1,\qquad
 t=(H(x,y)H(x,y)^*)r,\qquad t+q=1.
\]

Here \(q\) is point-pair quadrance and \(t\) is the project's complementary point-pair spread. This convention does not introduce an independent angle between two incident lines. The reciprocal is applied on the right. Existence and uniqueness of the two readings under the partial input condition precede the commutativity proof. For the hyperbolic partner the prior signed construction retains its domain restriction.

## 4. Return from a single reading

[Projected](NativePairedActionsReturn.lean) supplies one complete projection of the ratio relation, without a tag indicating which. For a reading \(A\), a value is missing if it occurs somewhere but is absent from an entire row. Contact picks out pairs carrying a missing value. The unit is the unique non-origin value among the diagonal and missing values. These characterizations are proved under the decoding hypotheses.

[Reconstitute](NativePairedActionsReturn.lean) uses only that reading. It scans the contact relation at the detected unit. [Calculates](NativePairedActionsArithmetic.lean) tests operations on the reconstructed table using any compatible frame with this unit. [Frame.same_ratios](NativePairedActionsInvariant.lean) and the arithmetic proof remove dependence on the transverse mark.

Two sets of sufficient hypotheses are useful.

1. **Synchronized motion.** The earlier [MotionData](../work-native-table-response/NativeTableResponseMotionData.lean) requires local incidence geometry, an occupied cell and synchronization of responses on probe classes. [motion_arithmetic](NativePairedActionsSelection.lean) recovers the arithmetic and both readings, and proves equivalence of all paired actions between the input and reconstructed tables. These conclusions hold even if some original labels change.
2. **Partial observations.** [Input](NativePairedActionsReply.lean) requires the frame and consistent responses at occupied cells. [Occupied](NativePairedActionsReply.lean) asks for at least one observation for each axial pairing value. A reading still means its complete graph. Under these hypotheses [Input.feedback](NativePairedActionsReturn.lean) gives a fixed table retaining every occupied entry. Any other fixed table on that carrier with the same reading agrees pointwise and has the same unit and origin. [Input.pair](NativePairedActionsReading.lean) gives the earlier reciprocal partner via remeasurement, which agrees with reconstruction by [Input.same](NativePairedActionsReturn.lean).

[Sound.survival](NativePairedActionsSurvival.lean) characterizes survival of every paired action under rereading by commutativity. [Input.comm](NativePairedActionsBootstrap.lean) derives it from occupancy, using [centrality of cubes](NativePairedActionsVisible.lean) and [finite differences](NativePairedActionsCubes.lean). The [deletion example](NativePairedActionsExamples.lean) removes entries in the origin column while preserving the required observations. It demonstrates why completion can matter even with all the symmetries intact.

## 5. Isolate the label test

The [chord test](NativePairedActionsReply.lean) for an axial \(x\) seeks widths and a nonzero step satisfying

\[
 w+xw=1,\quad v+uv=1,\quad x+t=u,\quad v+j=w,\quad
 ((jw)z)w=vt.
\]

With no width, the prescribed output is the origin. [density_iff](NativePairedActionsDensity.lean) proves this relation singles out \(z=(1+x)^3\) without assuming multiplication commutes. The order and occurrence of the width factors are substantive parts of the test.

[unit_iff](NativePairedActionsSelection.lean) states

\[
 \mathrm{Rebuilds}(K)\quad\longleftrightarrow\quad
 \mathrm{MotionData}(K)\land
 \bigl(\forall z,\ K(e,e,z)\ \Rightarrow\ \mathrm{MeasureAt}(e,z)\bigr).
\]

For example, at the unit the response is \(2^3=8\). The uncubed table gives \(2\). Starting with any datum, [first_unit](NativePairedActionsSelection.lean) and [first_example](NativePairedActionsExamples.lean) prove that the uncubed table preserves the same paired actions, readings and arithmetic and fails the unit test. Existence of an initial datum is a premise of this comparison.

## 6. What folds back

[Rebuilds](NativePairedActionsBootstrap.lean) is equivalent to the preceding compact datum and to the existence of a unique partner under the prior closure condition. The [report](NativePairedActionsReport.lean) carries the conditional derivations through the [supported solution](NativePairedActionsSolution.lean). [Input.solution](NativePairedActionsDual.lean) obtains both closed drawings on the represented plane given coverage and settling. The converse recovers the unit test and arithmetic for its compact partner.

The audit verifies those implications in Lean. It does not derive the geometric and response hypotheses from the bare assertion that the relational structure is reproduced. The remaining problem includes finding joint constraints that force the unit test while excluding the uncubed case. The proof inventory also retains Lean's inference rules, identity, quantification and inductive types.
