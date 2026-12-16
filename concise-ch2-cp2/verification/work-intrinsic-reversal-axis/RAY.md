# Recovering the two adjoints from the signed tables

There are two related questions. The sign of a homogeneous generator depends on the pairing used for its adjoint. The geometry of a returning comparison table also supplies two operators on its own rows. We can recover both row operators from the original entries, then test whether one scalar quarter-turn connects the homogeneous generators in every direction.

## Which side has which sign?

Write \(h\) for the pairing on the two coordinates, linear in the first argument. The [homogeneous formulas](../work-intrinsic-product-cycle/CycleForms.lean#L19) are
\[
 B_v(t,p)=(h(p,v),tv), \qquad C_v(t,p)=(-h(p,v),tv).
\]

| Pairing used to take the adjoint | CH² boost \(B_v\) | CP² generator \(C_v\) |
|---|---|---|
| Positive \(h_+\) | self-adjoint | skew-adjoint |
| Indefinite \(h_-\) | skew-adjoint | self-adjoint |

Thus the proposed assignment holds when both operators are compared using \(h_+\). Each is skew-adjoint relative to the form preserved by its own geometry. These are algebraic statements about infinitesimal generators. They hold over the [field interface](../work-field-witness/ClaudeField.lean#L10) even if \(-1\) has no square root.

## Reading the signs without a field

The native calculation starts with [`ReturnsAt K e f o`](../work-native-total-comparison/NativeTotalCompare.lean#L38). This includes [`Trial`](../work-native-total-comparison/NativeTotalBasis.lean#L43) and equality of the table with its prescribed reconstruction. The trial includes a constant row, an origin, an axis orbit, orientation and a stable swap. The swap hypothesis already requires a symmetry exchanging the marks. The new axis tests identify the specific adjoint graphs without taking either graph as an additional input. Deriving these requirements from a more primitive account of reproduction remains a separate problem.

Let \(Q=\mathrm{Links}(K)\). Write \(K_+=K\) and let \(K_-\) be the [recovered partner](RaySigned.lean#L29) `Dual Q e false`. In field coordinates these read \((1+h(x,y))^3\) and \((1-h(x,y))^{-3}\). The latter is the project's [extended chart](../work-intrinsic-product-cycle/CycleChart.lean#L66). It records the origin at a zero denominator. Such a pole is a statement about the extended table. It does not give a finite inverse of zero or assert that a pole occurs inside the open ball.

For a scalar probe \(a\), use the two matched points \(A=(a,0)\) and \(B=(0,a)\). Lean constructs the match by incidence using `Grid Q e f o a b`. Define the notation \(Z(x,y)\) for \(K_+(x,y)=o\) and \(P(x,y)\) for \(K_-(x,y)=o\). Every compact zero is an [incidence](RayTranspose.lean#L29), and the converse holds. The [two lists of zeros](RayAxes.lean#L29) over all matched probes determine a row.

| Output row | Test on the first axis | Test on the second axis |
|---|---|---|
| [\(u=Hx\)](RayAxes.lean#L61) | \(Z(u,A)\iff Z(x,B)\) | \(Z(u,B)\iff Z(x,A)\) |
| [\(u=Rx\)](RayAxes.lean#L82) | \(Z(u,A)\iff P(x,B)\) | \(Z(u,B)\iff Z(x,A)\) |

Each pair of tests characterizes its output exactly when applied to all matched probes. Both outputs exist and their incidence rows are determined. In the recovered coordinates
\[
 H(a,b)=(b,a),\qquad R(a,b)=(-b,a).
\]
These are the [self-adjoint exchange and skew-adjoint rotation](../work-intrinsic-modulus/ModAnti.lean#L28) on the same plane. At the level of rows they satisfy \(H^2=I,\ R^2=-I,\ HR=-RH\). Both preserve \(K\) when applied to both arguments. The [full transpose identity](RayTranspose.lean#L71) gives more than the locations of zeros. Away from poles,
\[
 K_+(Rx,y)\,K_-(x,Ry)=1.
\]
At a pole, the compact entry is zero and the negative entry is the pole marker. The proof moves the rotation across the pairing [before cubing](RayTranspose.lean#L51). It never assumes injectivity of cubing on arbitrary scalars.

## When do the two signs yield a common scalar?

We chose to hold the reference \(Hx\) fixed while turning the first argument. No value for the comparison is specified. The [test](RayClassify.lean#L29) asks for
\[
 \exists x\ne o,\qquad K(x,Hx)=K(Rx,Hx)=K(R^2x,Hx).
\]
The following are equivalent under `ReturnsAt`.

1. The test passes at some nonorigin point. It can then pass on **every** realized diagonal different from the constant-row value \(e\).
2. For some nonorigin \(x\), the signed swap \(y=Rx\) has no common compact zero with \(x\). [`probe_roots`](RayProbe.lean#L30) states this with the two axis observations alone, without naming an operator or a field.
3. A nonzero direction is invariant under \(R\). [Zero ray spread](RayCriteria.lean#L63) detects this direction. The points still move. [Their side quadrance](RayClassify.lean#L87) is \(2h(x,x)\ne 0\).
4. The reversed outputs of one comparison are incident. The [output law](../work-intrinsic-product-cycle/CycleTest.lean#L24) and [product cycle](../work-intrinsic-product-cycle/CycleLoop.lean#L37) give \(j=i^\dagger=-i,\ ij=1,\ i^2=-1\).
5. [`CentreRoots`](../work-intrinsic-centre/CentreBase.lean#L24) holds. Every central involution on rows has a central square root. Here the key case is a label-preserving central motion squaring to the half-turn.
6. There is a [signed comparison at the same diagonal](RaySigned.lean#L37). Choose the compact point \(x\) and an aligned interior point \(y\) of the negative chart with equal diagonal labels. Require \(K_+(x,Hx)=K_+(-x,Hx)=K_-(Ry,Hy)\). The transfer uses the recovered [ball coordinates](../work-intrinsic-temperature-return/TempBall.lean#L70).

The exchange makes the pairing with the reference self-adjoint. So does the [mixed pairing](RayCells.lean#L29). On this part of the scalar axis the [cube is injective](RayCubic.lean#L29). Comparing \(x\) and \(-x\) against the same reference therefore [forces](RayRetain.lean#L29) their pairing to vanish and the shared label to be \(e\). The joint test becomes
\[
 K(x,Hx)=e,\qquad K(Rx,Hx)=e.
\]
Ordinary return already realizes [each equation separately](RayRadius.lean#L53) on every available diagonal. The two directions can be obtained by rescaling \((1,0)\) and \((1,1)\). The issue is whether **one point** realizes both equations. In coordinates these are \(a b^\dagger+b a^\dagger=0\) and \(a a^\dagger=b b^\dagger\) for the same \(x=(a,b)\).

For example, in the countable complex model take \(x=(1,-i)\). Then \(Hx=(-i,1)\) and \(Rx=(i,1)=ix\). Both pairings with \(Hx\) vanish. The three compact entries all equal \(1\), although \(x\ne Rx\).

When the test passes, the [two invariant lines](RayClassify.lean#L49) for this frame are generated by \((1,-i)\) and \((1,i)\). The eigenvalues are \(i\) and \(-i\) respectively. The lines are [orthogonal](RayPerp.lean#L51), meet only at the origin and are [exchanged by \(H\)](RayMirror.lean#L28). Every point has an [orthogonal decomposition](RaySplit.lean#L65) with unique scalar coefficients in the chosen frame. Representatives of a row need not be unique.

## What the fixed state contains

[`probe_return`](RayProbe.lean#L50) gives the test entirely in terms of matched probes and labels. The points \(x,Hx,Rx,R^2x\) and the repeated label can all be found in the radial hull of stage one. The same witnesses then [belong to every nonempty radial fixed state](RayInside.lean#L76). The hull is part of this statement. [`Range.Fixed`](../work-intrinsic-comparison-range/RangeFixed.lean#L31) uses the update followed by radial closure.

On field models, [`retained_operator`](RayModels.lean#L25) identifies the test with existence of one homogeneous \(J\) satisfying \(J^2=-I\) and \(JB_v=B_vJ\) for all \(v\). The [commutant calculation](../work-intrinsic-product-cycle/CycleCentre.lean#L26) forces \(J=iI\), \(J^{*_{+}}=-J\) and \(C_{iv}=JB_v\). The nonscalar \(R\) exists in every returning table. The scalar \(J\) is a stronger conclusion.

* [`retained_complex`](RayModels.lean#L45) constructs the witnesses in the countable complex model without a field premise on this theorem.
* [`unique_without_retention`](RayModels.lean#L60) exhibits a [second model](../work-intrinsic-phase-growth/GrowthModel.lean#L69) satisfying [signed comparison and positive cubic reproduction](../work-intrinsic-six-phase/SixCounter.lean#L33), [expansion](../work-intrinsic-return-energy/ReleaseReturn.lean#L23) and [persistence](../work-intrinsic-retained-state/HistoryReturn.lean#L27). Every point is generated after radial closure and the nonempty radial fixed state is unique within that table. No nonorigin point passes the joint test.

The [countermodel parameters](../work-intrinsic-phase-growth/GrowthModel.lean#L33) explain the scale obstruction. The model already has a nonzero skew scalar \(j^\dagger=-j\) with \(j^2=-t\), \(t^2=2\). It has no scalar squaring to \(-1\). The sign alone does not normalize the square.

These examples separate retaining prior relations in a growing state from retaining one comparison as just one input changes. The latter test has been characterized, with no change to the datum. Its existence cannot follow from the conjunction satisfied by the second model. A further consequence of the intended reproduction principle would have to distinguish these models. Neither model proves uniqueness of an analytic geometry or completeness of the scalar field. No classification into families is used.

## Scope of the verification

This extension to the previous 73 modules adds 22 modules, 62 theorems and zero definitions. The [statement inventory](ray-propositions.md) lists all 313 local theorems and eight earlier definitions with hypotheses and source locations. The [audit](ray-audit.json) also lists generated helpers and the transitive dependencies.

| Claim | Input retained in the statement |
|---|---|
| Recovery of \(H,R\), the signed transpose, the separate axis tests and the selection equivalences | A returning relation with its marks |
| Identification and splitting of the two lines | The same return and a passing pair of reversed outputs, with chosen representatives |
| Translation to homogeneous operators | The algebraic field interface |
| A model with the joint test and a model without it | Neither example theorem takes a mathematical hypothesis |

The 59 native results use **3,721** distinct declarations in total. The verifier rejects dependencies on either field-model namespace for these proofs. The other three new theorems translate the criterion to field models and prove the two examples. Earlier modules and the elaborator remain available when building the sources.

The [replay log](ray-replay.log) records **10,607** proofs among **14,546** kernel declarations. Replay began with no imports and trust level zero. The check rejected a deliberately corrupted proof. All axiom lists were empty. Mathlib, quotient primitives, `Classical.choice`, `propext` and `Quot.sound` were absent from the replayed dependencies.

For each proof in that closure the verifier checked [verified-bit membership](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean#L18) and [first-stage membership in every radial fixed state](../work-intrinsic-comparison-range/RangeReturn.lean#L27) on the constructed table, on the countable complex model and universally under `WholeComparison`. Each recording uses the theorem with its full type, including any hypotheses. Recording \(A\to B\) does not supply a proof of \(A\). The kernel and Lean's type theory remain the checking framework.

From this independent copy, with its existing sibling verification packages and Lean 4.29.1 toolchain, run

```sh
python3 -B run_ray.py --inventory
python3 -B run_ray.py --save
python3 -B ray_inventory.py
```

The first command checks source coverage. The second elaborates the local modules together and rechecks the dependency closure in an empty kernel environment. The third validates the stored hashes and renders the elaborated statements. The source archive includes the local modules and reports. Rebuilding requires the same predecessor packages and toolchain.
