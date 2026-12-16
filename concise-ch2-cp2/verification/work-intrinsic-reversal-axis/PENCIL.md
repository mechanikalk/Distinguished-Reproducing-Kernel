# Two adjoint laws and one return test

[Operators](PencilSelection.lean#L44) · [Table theorem](PencilTable.lean#L81) · [Counterexample](PencilSigned.lean#L51) · [Checked statements](pencil-propositions.md) · [Replay](pencil-replay.log)

## Which operator belongs to which side?

For a direction \(v\), let \(B_v\) be the infinitesimal boost of the hyperbolic model and \(C_v\) the infinitesimal rotation of the compact model. In the project's convention for the Hermitian pairing these act by
\[
 B_v(t,p)=(h(p,v),tv),\qquad C_v(t,p)=(-h(p,v),tv).
\]
The pairing matters. The [block calculations](../work-intrinsic-product-cycle/CycleForms.lean#L23) give both rows below.

| Pairing on the homogeneous coordinates | CH² boost \(B_v\) | CP² generator \(C_v\) |
|---|---|---|
| Positive \(h_+\) | self-adjoint | skew-adjoint |
| Indefinite \(h_-\) | skew-adjoint | self-adjoint |

These are infinitesimal operators. Both adjoint laws apply to the algebraic field models, including ones without a square root of \(-1\). The stronger question is whether there is a **single** \(J\) with
\[
 J^2=-I,\quad J^{*_{+}}=-J,\quad JB_v=B_vJ,\quad C_{d(v)}=JB_v
\]
for every direction. The map \(d\) must also preserve the whole compact comparison table. The [mixed product law](../work-intrinsic-product-cycle/CycleReturn.lean) reads \(C_{d(v)} B_w=B_v C_{d(w)}\). It holds together with comparison preservation precisely for \(d(v)=iv\), \(i^2=-1,\ i^\dagger=-i\).

The existing [both_tables](../work-intrinsic-product-cycle/CycleModel.lean#L33) theorem then gives preservation of the negative chart as well. In the [real model](../work-intrinsic-product-cycle/CycleModel.lean#L88) both individual adjoint identities and the product sign reversal already hold. The [obstruction for identity involution](../work-intrinsic-product-cycle/CycleModel.lean#L76) concerns simultaneous compatibility and positive cubic reproduction. This distinction explains how a real incidence source can exist without passing the stronger reproduction test.

## One chart for the whole calculation

Use the existing [field interface](../work-field-witness/ClaudeField.lean#L10). It includes a commutative field with involution, a decision of equality in Prop, anisotropy for two norms and closure of sums of two norms. In particular these remain hypotheses of the general theorems. Write \(N(c)=cc^\dagger\).

Let \(K(x,y)=(1+h(x,y))^3\) denote the scalar entry of the compact table. A [positive](../work-intrinsic-design/DesignChart.lean) finite chart sum \(A\) [reproduces](../work-intrinsic-design/DesignBridge.lean) when
\[
 A_v[K(x,v)K(v,y)]=K(x,y).
\]
The [homogeneous extension](LiftCubic.lean#L88) follows even for endpoints outside the affine chart. The ordinary average has mass 1 and the earlier angular rule has mass 4. [GaugeMass](GaugeMass.lean#L36) checks why an unweighted reading cannot identify them.

In the existing [orthogonal frame](../work-intrinsic-design/DesignRotation.lean#L14), write \((a,b,c)=R(1,v)\). The [weighted reading](SliceBase.lean) is
\[
 z=a^{-1}b,\qquad L(f)=12 A_v[N(a^2 b) f(z)] .
\]
The weight vanishes if either coordinate is zero. This removes dependence on the value of the inverse at zero. The frame and the reading are choices in this test. We have no proof that primitive return requires these choices. [The chart moments](PencilLift.lean#L53) force \(L(1)=4,\ L(z)=L(z^2)=0\). A direction is live when its [indicator](PencilSupport.lean#L38) has nonzero weight. No unit circle, angular identity, number of live directions or quarter-turn occurs as a further hypothesis here.

## The all-pairs test

Write \(W(x,y)=K(x,y)K(y,x)\). For each pair let
\[
 m_{xy}(z)=\tfrac12\big((1+z^2)x+(1-z^2)y\big).
\]
This uses the squared direction from the projective spread calculation. For parameter \(t=z^2\) it is the [unique affine parametrization](PencilEdge.lean#L34) with endpoints at \(+1\) and \(-1\). The choice to use this parametrization is part of the proposed test.

For the **same** \(A\), the following conditions are equivalent.

1. [Preserve every old zero](PencilTable.lean#L31). Whenever \(W(x,y)=0\), require \(L_z[W(x,m_{xy}(z))W(m_{xy}(z),y)]=0\).
2. [Preserve the full table](PencilTable.lean#L51). For all \(x,y\), including nonzero entries, the left side in 1 is \(2(W(x,x)+W(y,y))W(x,y)\). The diagonal factor follows from 1.
3. [Retain one old zero in the reversed product](PencilCycle.lean#L28). Put \(e=(1,0)\), \(u=(z^2,0)\) and \(P(z)=K(e,u)K(u,-e)\). Then \(L(PP^\dagger)=0\). This suffices even after insertion of a second path between arbitrary endpoints through the same \(u\).
4. [Use both signed comparisons](PencilSigned.lean#L27). At each live \(z\), take \(u\) by incidence multiplication of \((z,0)\) by itself. The compact comparison from \(e\) to \(u\) returns the origin or the negative comparison from \(u\) to \(e\) returns it. The latter uses the [project's pole convention](../work-intrinsic-product-cycle/CycleChart.lean#L66). A pole is a zero of the denominator. No finite inverse of zero is asserted.
5. [Recover a unique angular functional](PencilRule.lean#L22). There is a compatible \(i\) with \(i^2=-1,\ i^\dagger=-i\) and \(L(f)=f(1)+f(-1)+f(i)+f(-i)\) for every \(f\). [Uniqueness](PencilCycle.lean#L48) applies to \(L\) across passing charts over the same field. It leaves orientation and the original chart sum undetermined.
6. [Recover angular reproduction and retain the marked spread](PencilSpread.lean#L20). For a reading \(T\) of the recovered row spread, the incidence order gives \(L(T)\preceq L(T^2)\). The opposite inequality follows from angular reproduction. Such a reading [exists](AngularSelection.lean#L17).

The key step is [pointwise](PencilPath.lean#L35). Positivity turns the zero in 3 into \(P(z)=0\) on the live support. This means \(z^4=1\). The [remaining angular identity](PencilAngular.lean#L60) then follows from the three chart moments. Neither 1 nor 3 names a field extension.

[Existence of a passing chart](PencilTable.lean#L81) is equivalent to existence of the common operator above and to [orthogonal reversed outputs](PencilSelection.lean#L36). This is an existential equivalence over a fixed field. It makes no claim that all reproducing charts in such a field pass. [pencil_model](PencilSelection.lean#L67) constructs a passing chart on the countable complex model with no external mathematical premise.

## What still has to be derived?

**Cancellation matters.** [pencil_loss](PencilLoss.lean#L24) exhibits one algebraic field with no square root of \(-1\) and one chart \(A\). Its compact and signed comparison tables satisfy [Separation](../work-intrinsic-six-phase/SixCounter.lean) and the project’s [expansion](../work-intrinsic-return-energy/ReleaseReturn.lean#L23) and [persistence](../work-intrinsic-retained-state/HistoryReturn.lean#L27) laws. The same \(A\) reproduces all homogeneous pairs, yields an exact angular sum, and gives \(L(P)=0\). Nevertheless \(L(PP^\dagger)\ne 0\), and the spread diagonal strictly decreases. [signed_failure](PencilSigned.lean#L51) finds a live square missed by both signed tests. The first zero can arise from cancellation of opposite contributions, as [slice_cancel](PencilCancel.lean#L29) verifies.

**Growth must be distinguished from this comparison.** On a passing chart, [edge_eval](PencilEdge.lean#L53) gives
\[
 L_z[f(m_{xy}(z))]=2(f(x)+f(y))
\]
for every function \(f\). Even pointwise, [every live intermediate is an endpoint](PencilTable.lean#L67). Four directions survive before squaring, while the squared reading sees just two endpoints. Hence this particular rule cannot itself supply a new intermediate point. It also explains why the formula in 2 holds for arbitrary tables after the test passes. The selection occurs in proving that the compact table forces this restriction under the proposed return test.

The model and counterexample use the [same formula](SliceBase.lean#L23) for the reading. Its values on the two designs are checked for every function in [SliceFour](SliceFour.lean#L14) and [SliceSix](SliceSix.lean#L14). No classification by families is used. The outstanding issue is to derive the additional return test, or an adequate replacement, from a stronger account of what earlier relationships the datum retains. The counterexample precludes a derivation from just the laws it satisfies. The constructions do not identify the full analytic CH²/CP² spaces, establish metric completeness, or prove uniqueness of the entire solution.

## Verification scope

The extension after the 49-module spread inventory adds 24 modules, 63 theorems and six definitions. These definitions name the coordinate ratio, weight, weighted functional, product through a squared direction, point indicator and affine parametrization. None asserts a selection law.

Use the independent verification checkout with its existing sibling packages and pinned Lean toolchain. The source archive contains this extension and local verification files. It relies on the sibling packages for the earlier imports. From this directory run

```sh
python3 -B run_pencil.py --inventory
python3 -B run_pencil.py --save
python3 -B pencil_inventory.py
```

The first command checks and lists the local source statements. The second elaborates the combined sources and sends their transitive proof dependencies to an initially empty Lean kernel environment at trust level zero. It also tests rejection of a corrupted proof. The last command verifies the saved coverage and renders the elaborated statements.

The [machine-readable audit](pencil-audit.json) records the inputs, dependencies and axiom lists. The replay checked 251 local theorem roots across 73 modules and 10,537 proofs among 14,475 declarations in the dependency closure. It found no axiom dependencies, Mathlib, or uses of `Classical.choice`, `propext` or `Quot.sound`. The runner uses Lean to elaborate terms. The replay starts with zero imported modules. The predecessor examples are linked for context and are counted in the replay only if present in the recorded dependency closure.

The membership passes cover all 10,537 proof statements, including their hypotheses. They use the constructed table, the countable complex model, and a general result under `WholeComparison`. Recording a conditional theorem preserves its hypotheses. This audit covers the specified development and the proof terms it uses. Lean's kernel and type theory remain the checking framework.
