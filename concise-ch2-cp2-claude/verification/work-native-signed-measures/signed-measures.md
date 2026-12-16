# How the two measurements recover arithmetic

[Joint](NativeSignedMeasuresTests.lean) takes a single binary incidence relation \(I\) on a carrier. [joint_recovery](NativeSignedMeasuresRecovery.lean) proves that the following three tests together are necessary and sufficient for existence of a reconstructed signed state with both compact decoders.

1. The [weak sketch](../work-native-state-symmetry/NativeStateSymmetrySketchCore.lean) has witnesses. This tests an empty origin row, an active pivot, a transverse direction, reversal and row separation along the pivot axis, two detecting pencils, an axis exchange, homogeneity, a slide, axial readings and motions preserving absence of common neighbours. The [preceding guide](../work-native-state-symmetry/state-symmetry.md) spells out these conditions.
2. Compose any two origin-fixing parallels in both orders. For each such pair there must be some point whose row cannot be empty and for which the two outputs have equal incidence rows. The point may depend on the pair.
3. Some point is incident to its opposite. The opposite is characterized by nontrivial origin-fixing parallel involutions on rows. The point need not be the initial pivot.

All three tests are given by incidence and relations on points. The theorem produces a suitable unit without naming it in the input. No scalar carrier, field operations, comparison labels, quadrance or spread graphs occur among these hypotheses.

## Why one row suffices

[meet_value](NativeSignedMeasuresCoincidence.lean) takes two origin-fixing parallels acting the same on one active row. An incidence at that row supplies a nonzero pairing \(b\). If the parallels take the pivot to \(u,v\), the equal output rows imply \(ub=vb\). Geometric cancellation gives \(u=v\). Constructively the proof splits equality on the axis and uses inequality to show that the input row would have to be empty. It does not choose an incidence from a double negation.

The earlier action law now gives agreement on every row. Applying this argument to the two composites proves [meet_commute_iff](NativeSignedMeasuresMeeting.lean). An actual meeting for each pair is still required.

## The origin and the excluded points

For either sign the [spread at the origin](NativeSignedMeasuresOrigin.lean) is exactly the projective conjugate relation applied to the pivot \(e\). Even before normalization, this reduces the test to one output. If a parallel takes \(e\) to that output while fixing the origin and one active row, the meeting argument with the identity forces the output to be \(e\).

[origin_normal](NativeSignedMeasuresFixed.lean) proves the equivalence of contact of \(e\) with its opposite, the spread reading \(t(o,o)=e\), and the quadrance reading \(q(o,o)=o\). [start_quadrance](NativeSignedMeasuresTests.lean) therefore gives an alternative calibration test using only the computed diagonal at the origin for either sign, together with the sketch and pairwise meetings. A diagonal condition alone does not imply the sketch.

Using the recovered pairing \(P\), write \(H_\pm(x,y)=1\pm P(x,y)\). This project uses the convention

\[
 t_\pm(x,y)=\frac{H_\pm(x,y) H_\pm(x,y)^*}{H_\pm(x,x)H_\pm(y,y)},
 \qquad q_\pm(x,y)+t_\pm(x,y)=1 .
\]

The compact sign has a unique pair of readings at every cell. On the negative sign, [pole_pair](NativeSignedMeasuresContact.lean) proves
\[
 I(-x,x)\quad\Longleftrightarrow\quad P(x,x)=1 .
\]
Thus [pole_domain](NativeSignedMeasuresBoundary.lean) excludes a pair exactly when a diagonal factor vanishes. More precisely, its positive domain condition is \(\neg I(-x,x)\land\neg I(-y,y)\). A missing diagonal of either negative projection is equivalent to contact with the opposite. When a reading exists, [pole_incidence](NativeSignedMeasuresBoundary.lean) identifies zero negative spread with \(I(-x,y)\). This concerns the algebraic domain of the ratio. A choice of the interior complex hyperbolic ball would require additional structure.

For example the origin reads \((0,1)\) on both signs. The selected unit \(e\) reads \((0,1)\) on the compact diagonal and has no negative diagonal reading. All possible pivots can be recognized from the excluded points by [repivot_reading](NativeSignedMeasuresTests.lean), which also tests row separation on the proposed axis.

## One graph supplies the two signs

Starting from either full compact graph \(A\), [SignedRead](NativeSignedMeasuresReadings.lean) uses the occurrences and omissions of values in the rows of \(A\) to recover incidence and a unit. It evaluates the projective definitions at these recovered data. The [proof](NativeSignedMeasuresRecovery.lean) shows that this recovers both signed graphs at all pairs with the correct domains. The sign index selects which recovered metric to read. The decoder needs no tag identifying the input as quadrance or spread.

The same input returns the original table and the [seven operation graphs](../work-native-relational-frame/relational-frame.md). Slides give addition and paired actions give multiplication on the scalar axis. Subtraction solves the addition equation. Exponents are marked by successive unit steps. AND and OR act on the two idempotents. Reciprocals are two-sided on nonzero scalars. This is a proof about relations. It uses a complete compact graph, with no result asserting that one sample or a partial negative graph suffices.

[signed_repeat](NativeSignedMeasuresReturn.lean) gives the signed laws again after each permitted reconstruction. The [supported result](NativeSignedMeasuresSolution.lean) recovers the conditional report and preserves the previous membership predicate. The [lifted drawing theorem](NativeSignedMeasuresDual.lean) retains coverage and settling.

The [earlier classification](../work-native-state-symmetry/NativeStateSymmetryUniqueness.lean) still applies. The unit fixes the labels for given incidence. Opposite units give distinct labelled solutions that correspond when the output moves along with both inputs. Selecting the incidence across carriers and deriving the joint tests and prescribed response rule from primitive reproduction remain open. Internal recovery of conditional laws and an empty axiom list do not establish a foundation independent of Lean's rules.
