# A row comparison that gives geometry and arithmetic

Write \(Q(x,y)\) for contact, \(o\) for the origin, \(e\) for the pivot and \(f\) for the second axis. A point is interrogated through its entire incidence row \(w\mapsto Q(x,w)\). For a table \(K\) the symmetric contact relation at \(o\) is \(K(x,y,o)\lor K(y,x,o)\). The reconstruction compares every output label. Two tables with the same symmetry group can still fail this comparison.

## Read a factor before defining numbers

[RowChart](NativeRechartAtlas.lean) translates every column probe by a displacement \(y\). A row \(u\) represents the result when
\[
 Q(x,y+v)\ \longleftrightarrow\ Q(u,v)
\]
for all translated probes. In Lean this uses parallel relations on incidence pencils. The displayed addition abbreviates the resulting point shift. [row_test](NativeRechartRows.lean) proves the equivalence with the displayed rule. Two representatives agree on all probes.

For a nonempty row away from contact, [RowFactor](NativeRechartFactor.lean) reads the image of \(e\) under a central scaling carrying \(u\) back to \(x\). We set the factor of the empty row to \(e\), and the factor at contact to \(o\). These normalizations are part of the definition. Under the sample conditions, Lean proves that this label is
\[
 H(x,y)=1+P(x,y),
\]
where \(P\) is the previously recovered pairing. The definition of the factor has no pairing, unit addition or scalar multiplication operation. The proof uses incidence separation and uniqueness of the scale at a nonzero row.

## Recover both measurements

[PointBalance](NativeRechartMeasure.lean) compares the central scalings on two diagonal and two crossed entries, then shifts to the unit. Written using the recovered operations, its equations are
\[
 d=H(x,x)H(y,y),\quad c=H(x,y)H(y,x),\quad
 d\ne0,\quad t d=c,\quad t+q=1 .
\]
Here \(q\) is quadrance and \(t\) is the complementary spread in this development. The order of multiplication matters at this stage. [row_values](NativeRechartGeometry.lean) proves existence and uniqueness for every compact pair. [rows_projective](NativeRechartGeometry.lean) identifies the construction with the projective metric.

[OppositeFactor](NativeRechartOpposite.lean) reverses the displacement before reading the factor. The same comparison then uses \(1-P(x,y)\). The resulting pair exists exactly on `FreePair`, when neither diagonal is singular. It is unique there. No value is assigned to a singular measurement. This algebraic domain by itself does not select a positive complex hyperbolic ball.

## Recover arithmetic from the same factors

A probe \(v\) reads \(z\) at \(x\) if \(H(x,v)=H(z,e)\) and \(z\) is radial. [factor_probe](NativeRechartScalar.lean) shows that the unit shifts cancel. The following constructions need only the sample conditions.

1. Read the same probe at \(e\) and \(x\). If its two readings are \(y,z\), then \(z=xy\). Every radial \(y\) can be read at \(e\). This proves both directions of [factor_times](NativeRechartScalar.lean).
2. Read \(H(u,e)\) to obtain the unit step \(1+u\). For \(x\ne0\), find \(u\) with \(xu=y\), then take \(xH(u,e)\). Left distributivity gives \(x+y\). The zero case returns \(y\) directly. [factor_plus](NativeRechartSum.lean) gives equivalence with the pencil shift.
3. Reverse addition for subtraction. Start at the unit and close under successor and multiplication for generated powers. The idempotents are precisely \(o,e\). On these bits, conjunction is product and disjunction subtracts product from the sum. [factor_inverse](NativeRechartOps.lean) provides a unique inverse in both orders for every nonzero radial scalar.

These equations explain the verified relations. The primitives use only incidence, parallel maps, witnesses and logical closure. Checking that the constructions satisfy the previously proved laws uses the earlier geometry. In particular, the existence proof for the addition witness uses the derived division theorem.

## Reproduce the signed tables

The chart has the implicit equation \(x=u+P(u,y)x\). [chart_equation](NativeRechartEquation.lean) proves that this is equivalent to shifting the row under the recovered spine and anchor. We specify the algebraic first-order response to an input direction \(w\) by
\[
 z=w+P(w,y)x+P(u,y)z .
\]
This is a rule on point relations. It does not require an analytic derivative. [Exterior](NativeRechartExterior.lean) starts with the normalized pair \(e,f\), preserves the label under elementary shears and scales it with either column. Applying it to the two transported directions gives the compact label. At a missing finite chart the two zero columns give zero.

[chart_dual](NativeRechartKernel.lean) proves that the result is \(H(x,y)^3\). The exponent comes out of this specified response and area law. [chart_cocycle](NativeRechartCocycle.lean) proves multiplication of labels under composition. [ChartPartner](NativeRechartPartner.lean) reads the label at the predecessor and assigns zero if no predecessor exists. This gives the reciprocal of the reversed-displacement label where it is nonzero. [ChartCouple.reverses](NativeRechartCouple.lean) recovers the compact table by going forward again.

## What still enters the proof

- [ChartBase and ChartSample](NativeRechartOrigin.lean) require an empty origin row, symmetry of contact, exchange of axes, a rotation condition on the pivot orbit and separation of specified probes. The generated origin row must have a label in every column and exclude the origin label. A radial zero return at the pivot must imply contact. These imply the spine and anchor. The measurement and scalar proofs above precede commutativity.
- [ChartTest](NativeRechartOrigin.lean) additionally transfers radial contact with the pivot to every constant label on the origin row. This pins the area seed and implies commutativity. [LocalCharts](NativeRechartLocal.lean) recovers the full table motion conditions given the local tests and exact recording agreement.
- [row_bootstrap](NativeRechartBootstrap.lean) takes a single inhabited graph that agrees with its own quadrance or spread reconstruction. Its return test searches for marks satisfying the chart conditions. It recovers both signed tables and the scalar operations. [rechart_live](NativeRechartState.lean) characterizes inhabited fixed tables. Reconstruction is idempotent, and a common measurement determines a unique fixed table up to pointwise agreement on the same carrier. The empty relation is also fixed.
- [RechartReport](NativeRechartReport.lean) is carried through all accepted levels. [ChartTest.rechart_solution](NativeRechartDual.lean) retains coverage and settling for closed drawings. A report carrying an implication still requires its antecedent.

The remaining selection problem is to force these geometric tests and construction rules from primitive relational reproduction and to obtain the intended full complex realization. The audit checks named axiom use in Lean. It leaves Lean's formation and inference rules in place.
