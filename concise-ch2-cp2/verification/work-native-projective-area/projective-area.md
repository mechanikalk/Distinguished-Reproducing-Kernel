# What the area construction proves

Write \(Q\) for incidence, \(e,f\) for the marked grid directions, and \(K(x,y,z)\) for a proposed table entry. The same carrier holds points and scalar labels. Agreement of relations means equivalence at every tuple. The development need not identify two arbitrary points just because their incident columns agree.

## Two measured areas

Let \(H(x,y)\) be the signed projective form, written \(1\pm\langle x,y\rangle\) in coordinates. Set \(u=H(x,x)\), \(v=H(y,y)\), \(a=H(x,y)\), \(b=H(y,x)\). The projective pairing is tested by incidences after dilating one argument. These readings can therefore be made before constructing \(K\).

[GramAreas](NativeAreaGram.lean) draws columns \((u,a)\) and \((b,v)\). The reference rectangle has area \(D=uv\). For \(D\ne 0\), compare two areas with it.

\[
  qD=\det\begin{pmatrix}u&b\\a&v\end{pmatrix},\qquad
  tD=ab.
\]

The [comparison proof](NativeAreaMetric.lean) identifies \(q\) with quadrance and \(t\) with the project's point–line spread. Adding the measured areas and cancelling \(D\) gives \(t+q=1\). For a reciprocal panel this works for both signs on their actual domains. No value is assigned to a normalized ratio when \(D=0\). Under [Planar](../work-native-symmetry-generation/NativeGenerationPlane.lean) the compact branch is total and single-valued. The negative branch can meet a null diagonal.

## Recovering the operations

The [earlier plane constructions](../work-native-incidence-calculus/NativePlaneArithmetic.lean) express addition by a grid and a corner test, and multiplication by a radial alignment of two grid points. [Area](../work-native-intrinsic-incidence/NativeDiagramArea.lean) combines these incidence predicates to evaluate a determinant. The [new diagrams](NativeAreaComputeArithmetic.lean) realize operations by particular choices of columns.

| First column | Second column | Oriented area |
| --- | --- | --- |
| \((x,0)\) | \((0,y)\) | \(xy\) |
| \((x,y)\) | \((-1,1)\) | \(x+y\) |
| \((x,y)\) | \((1,1)\) | \(x-y\) |

The second row locates the negative unit by incidence with \(e\). Unit area gives [two-sided inversion](NativeAreaCompute.lean) for nonzero scalars. Idempotents give the two bits, with product for AND and sum less product for OR. [Powers](NativeAreaPower.lean) start from the unit and multiply along unit increments on the carrier. The exponents are internally marked points. Uniqueness for all bases and marked exponents is equivalent to the absence of a positive return to zero, which follows under the plane conditions.

The definition replay for these eight graphs contains 30 declarations. Apart from the eight graphs themselves there are nine geometric definitions and thirteen logical declarations. The geometric list is Area, Grid, Corner, Origin, Radial, Same, Plus, Difference and Times. This makes the direction of dependence explicit. The determinant uses an existing construction of scalar operations from incidence, so it cannot independently justify those operations by assuming determinant arithmetic.

For either compact measurement, [the decoder](NativeAreaDecode.lean) reconstructs contact by finding a label attained somewhere and omitted from at least one row. It recovers the unit, quantifies over admissible frames and computes both signed tables. [Builds](NativeAreaBootstrap.lean) proves that the six decoded operation graphs and inversion agree with the area diagrams. The input to each decoder is just one measurement graph. The proof of correctness uses the plane conditions.

## Recovering the signed table

Fix \(y\), let \(h=1+\langle x,y\rangle\) and take the chart \(a=x/h\). The condition \(h\ne0\) is exactly absence of the edge \(Q(x,y)\). For a proposed displacement \(v\) corresponding to an input \(w\), [Sample](NativeAreaSample.lean) draws a second endpoint \(u=x+\lambda v\), with shift \(s=1+\langle u,y\rangle\) and chart point \(b=u/s\). The [finite test](NativeAreaSecant.lean) compares

\[
  s(b-a)=\lambda h w,\qquad \lambda\ne0,\quad hs\ne0 .
\]

The equality means agreement of the drawings. Clearing the denominators column by column gives \(v=\langle v,y\rangle a+hw\). Testing against \(y\) forces \(\langle v,y\rangle=h^2\langle w,y\rangle\). Hence the transport is

\[
  w\longmapsto h\bigl(w+x\langle w,y\rangle\bigr).
\]

Each admissible step gives this same criterion. If the unit has no self-contact, [one or two steps suffice](NativeAreaStep.lean) even when the first endpoint is exceptional. This is a finite identity. It uses no differentiability or analytic limit.

[Covariance](NativeAreaWedge.lean) gives the same ratio on every ordered pair with nonzero area. On the frame, [the determinant](NativeAreaVolume.lean) is \(h^2(1+\langle x,y\rangle)=h^3\). The exponent comes from two scaled directions and one additional factor from the rank-one term. The second branch uses the opposite first input and reverses the ratio. At a regular input its value is \((1-\langle x,y\rangle)^{-3}\). These are algebraic labels on the carrier.

## The missing chart point and the scope of uniqueness

[SignedRatio](NativeAreaMeasure.lean) explicitly returns zero at a missing chart point. There is also a criterion that does not specify that value. For a candidate \(K\), [Survey](NativeAreaTest.lean) requires all three of the following.

1. Every input pair has at least one output.
2. Whenever two signed form values are opposite, every output on one fibre is opposite to every output on the other.
3. For each opposite pair of nonzero axial values, some entry at either value agrees with a [finite area comparison](NativeAreaFinite.lean). There may be infinitely many such pairs.

At a zero form value the second rule applies to an entry and itself. [The fixed value proof](NativeAreaReflection.lean) forces that label to be zero. At a regular value a measured label propagates to the opposite fibre, then back to every entry on the first fibre. [survey_iff](NativeAreaSurvey.lean) proves necessity and sufficiency. It assumes no functionality, polynomial law or exceptional output. It requires a reciprocal panel and no self-contact at the unit. The [boundary test](check_boundary.py) checks that the statement of the criterion contains no totalized area ratio, cube, signed dual or prior calibration.

The reflection condition is a genuine constraint relating the signed form to the labels. Invariance under all existing table actions alone cannot imply recovery under the hypotheses here. [Transposition](NativeAreaTranspose.lean) preserves all actions and selected motions of any raw table having a selected motion. It keeps the incidence and changes at least one entry. In particular the same actions are compatible with different tables. Exact replay discriminates between them.

## What still has to be supplied

The local comparison theorems use a reciprocal panel. The larger construction uses Planar, comprising the frame, slides, Four, column maps, anchor, transpose, thinness and sweep conditions. [Generation](NativeAreaDual.lean) also uses Cover and Settled to obtain supported levels. Those conditions express availability of enough endpoints and consistency of the contact readings. Given this geometry, each branch produces a table satisfying the recovery tests. Recognizing a pre-existing table requires the constraints on its labels.

[SupportedArea](NativeAreaSolution.lean) preserves the prior membership predicate and the original twenty indexed readings. Its equivalence with Three attaches the area report at all accepted depths. It does not establish Three without premises. The two admissible orientations are distinct. Uniqueness for fixed geometry and branch, or uniqueness of a supported predicate for a fixed initial table, does not prove that there is only one geometry satisfying the primitive datum. The proofs do not internalize Lean's type theory, or derive the full classical complex model and its existence from the assertion that a proposition can be written.
