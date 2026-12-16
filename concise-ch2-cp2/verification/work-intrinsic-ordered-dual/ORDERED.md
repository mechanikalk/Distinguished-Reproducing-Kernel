# The CH² boost, the CP² rotation and a four-step return

[Combined theorem](OrderedEntry.lean#L35) · [Closed example](OrderedEntry.lean#L63) · [Inventory](ordered-propositions.md) · [Replay log](ordered-replay.log)

## Which generator is self-adjoint?

The answer depends on the form used to take the adjoint. With the positive Hermitian form as a shared reference the CH² boost is self-adjoint and the CP² rotation is skew-adjoint. Each generator is skew-adjoint for the form that its own motion preserves.

Write \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\). On the homogeneous coordinates \((t,x)\) the two forms are \(H_\pm((t,x),(s,y))=ts^\dagger\pm h(x,y)\). The [four identities](PolarCodeDual.lean#L25) hold simultaneously.

| Generator | Positive \(H_+\) | Indefinite \(H_-\) |
|---|---|---|
| CH² boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| CP² rotation \(C_v(t,x)=(-h(x,v),tv)\) | Skew-adjoint | Self-adjoint |

For example, with \(v=(1,0)\), on the time and first spatial coordinates the matrices are
\[
 B=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 C=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
\]
On that plane \(B^2=I\) and \(C^2=-I\). Both matrices have real entries. Detecting a complex scalar requires a test that relates directions and products.

The class of generators studied here fixes the lower block \(tv\). The [adjoint comparisons](PolarCodeForced.lean#L24) force the upper block within that class, even if its dependence on \(x\) is initially arbitrary. CH² and CP² name the paper's complex realization of the two signs. The Lean identities concern the algebraic generators, without taking exponentials or assuming a complete analytic field.

## How a four-cycle detects the phase

Write \(K(x,y,a)\) when the table assigns label \(a\) to the ordered pair \(x,y\). The common hypothesis `ReturnsAt K e f o` requires a trial at the marks and agreement with the saturated joint reading. Its [equivalent geometric form](RowsFold.lean#L37) requires the incidence spine, finite expansion with the reconstructed table and an area relation on the grid. It supplies a two-coordinate geometry and scalar arithmetic. The incidence relation `Links K` reads the compact zero comparisons. Two rows agree when they have the same incidence with every point. A [scalar code](PolarCodeBase.lean#L21) represents a unique axial label. Equations of codes here and below mean equality of the represented labels.

The [cycle test](OrderedCycle.lean#L35) mentions only \(K\). A total, onto, label-preserving relation \(D\) fixes a nonorigin point \(w\) and has transitions
\[
 x\longrightarrow y\longrightarrow z\longrightarrow t\longrightarrow x
\]
with different incidence rows at \(x,z\). Its order elsewhere is unrestricted. In particular the test does not require \(D\) to commute with the other motions.

**Why this works.** Construct a [directed difference](OrderedChord.lean#L34) \(a=x-z\) by testing its pairings with every point. It is nonzero. The first image represents \(b=y-t\), and the second represents \(-a\). Since \(D\) fixes \(w\), the pairings of \(x,y,z,t\) with \(w\) coincide. Both differences are perpendicular to \(w\). In the recovered plane they therefore lie on the same line. The [extraction proof](OrderedReverse.lean#L52) uses this line and the reversal to recover a unit scalar \(i\) with
\[
 i^\dagger=-i,\qquad i^2=-1.
\]
[Conversely](OrderedCycleBuild.lean#L35), fixing the first coordinate and turning the second through \(1,i,-1,-i,1\) gives the required cycle. There are [exactly two orientations](OrderedPhase.lean#L61), \(i\) and \(-i\). A scalar involution that fixes every element cannot pass this test, since it would identify the two orientations.

This establishes the following [equivalences](OrderedCycle.lean#L39) for any admissible marking of the same table.

* Every central involution has a central square root on rows. Centrality means commuting with every label-preserving transport on incidence rows.
* A reciprocal axial pair \(xy=1\) with \(K(x,y,o)\) admits the represented thermal response at both points for \(T=1/3\).
* For \(U=(1,0)\) and \(q=(0,U)\), some \(u\) makes the spatial components of \(C_uB_Uq\) and \(B_UC_uq\) agree and the first spatial components of \(C_u^2q\) and \(-B_U^2q\) agree. [These few readings](OrderedProbe.lean#L33) force \(u=iU\).
* A single direction map \(d\) works in both ordered identities for all \(v,w\),
\[
 C_{d(v)}B_w=B_vC_{d(w)},\qquad C_{d(v)}C_{d(w)}=-B_vB_w.
\]

## One action for both geometries

[Every successful map](OrderedProducts.lean#L35) has \(d(v)=iv\) with one orientation for the entire plane. Linearity of \(d\) is a consequence. The [operator](OrderedComplex.lean#L63) \(J(t,x)=(it,ix)\) is [skew-adjoint for both forms](OrderedComplex.lean#L32). It satisfies \(J^2=-I\), commutes with every \(B_v\), and gives \(C_{iv}=JB_v\). Hence [for every finite ordered list](OrderedPowers.lean#L59),
\[
 C_{iv_1}\cdots C_{iv_n}=J^n B_{v_1}\cdots B_{v_n}.
\]
After four factors the phase cancels. The order of the directions is unchanged.

On the point table the associated motion scales **the two spatial coordinates** by \(i\). This is distinct from multiplying every homogeneous coordinate by \(i\), which would leave a projective point unchanged. [The spatial action](OrderedGeometryReturn.lean#L35) preserves the original comparison labels, both signed tables, the chart regions, metric domains, quadrance and spread. Its square is the half-turn on rows. For a candidate scalar action, [a single compact zero](OrderedGeometryDouble.lean#L35) after two steps from the unit mark is equivalent to the phase test.

## What growth adds

The original finite expansion law preserves old observations and produces a fresh diagonal label. I also tested a stronger possibility for how the new relation is produced. [`ordered_grows K x`](OrderedGrowth.lean#L35) asks that every finite nonempty sample of endpoints reachable from \(x\) by central motions admit a fresh intermediate row \(z\). A single central motion \(M\) must take \(x\) to \(z\) and then \(z\) to one of those sampled endpoints. Fresh means that the row of \(z\) differs from every sampled row.

Under marked return, [one such starting point suffices](OrderedSelection.lean#L34). It must be a nonorigin point. Then the condition holds at every nonorigin point. Equivalently, [each central motion \(D\) has one central motion \(M\)](OrderedGrowth.lean#L62) whose two successive steps realize every transition of \(D\), with the original endpoints. The proof obtains this global conclusion from singleton tests and proves the converse for all finite samples.

[The exact scalar content](OrderedSelection.lean#L57) is the existence of the phase together with Pythagorean closure of the fixed scalars. Every \(a,b\) fixed by \(\dagger\) have a fixed \(c\) with \(c^2=a^2+b^2\). After choosing an orientation, [the two components](OrderedSplitParts.lean#L44) of any code \(s\) are
\[
 a=\frac{s+s^\dagger}{2},\qquad
 b=\frac{s i^\dagger+(s i^\dagger)^\dagger}{2}.
\]
They are unique, \(s=a+ib\), and [the code laws](OrderedSplitLaws.lean#L91) give conjugation, sum, product, norm \(a^2+b^2\), and the inverse \((a-ib)/(a^2+b^2)\) when \(s\ne0\). The [fixed codes](OrderedSplitRoots.lean#L49) are closed under the operations and have both inverse laws. These are constructions from the comparison geometry. They require neither a supplied field nor a choice of representatives.

### Thermal readings and limits on selection

At \(T=1/3\) a response is a represented norm \(w\) with \(d^3w^2=1\) for the diagonal label \(d\). [Responses along just the first axis](OrderedHeat.lean#L46) suffice for responses throughout the plane. [With asymmetric labels](OrderedSelection.lean#L77), the axis test is equivalent to the stronger growth rule together with the requirement that for every fixed \(a\), at least one of \(a,-a\) is a represented norm.

Three closed existence theorems delimit what can follow from these statements.

| Example | Checked conclusion |
|---|---|
| [Joint realization](OrderedEntry.lean#L63) | A whole comparison table has the cycle, stronger growth and all the responses. Every admissible marking of it gives the phase, both ordered laws and Pythagorean closure. |
| [Missing response](OrderedModels.lean#L52) | A returning table has the cycle and stronger growth but lacks the response at the unit. |
| [Missing cycle](OrderedModels.lean#L64) | A returning table has a unique radial fixed set, ordinary expansion and a continuing history. It has neither the cycle nor the stronger growth property. |

The last example rules out deducing the cycle from that particular combination of return and growth requirements. The remaining question is which feature of the intended reproduction law requires a fixed nonorigin point and a four-cycle, or one of its equivalents. The results select an algebraic complex structure when the test succeeds. They leave analytic completeness, uniqueness of CH²/CP² and the physical scale open.

## What was checked

The [inventory](ordered-propositions.md) gives the elaborated statements with their premises and local dependencies. This independent copy adds 116 named theorems and 19 definitions in 38 modules. The 272 inherited Lean sources agree byte for byte with the preceding `PolarPhase.zip`. The following groups account for the 19 definitions in this extension. The original marked return condition is unchanged.

| Role | Definitions |
|---|---|
| [Pairing and comparison](OrderedBase.lean#L35) | `ordered_h`, `ordered_eq2`, `ordered_eq3` |
| [Scalar and generator actions](OrderedBase.lean#L39) | `ordered_scale`, `ordered_boost`, `ordered_compact`, `ordered_act` |
| [Phase](OrderedBase.lean#L31) and [product tests](OrderedProbe.lean#L33) | `ordered_phase`, `ordered_products`, `ordered_probe` |
| [Incidence difference](OrderedChord.lean#L34), [cycle](OrderedCycle.lean#L35) and [growth](OrderedGrowth.lean#L35) | `ordered_delta`, `ordered_cycle`, `ordered_grows` |
| [Coordinates](OrderedGeometryPoint.lean#L33) and [images on the table](OrderedGeometryImage.lean#L36) | `ordered_geometry_point`, `ordered_geometry_action`, `ordered_geometry_image` |
| [Fixed components](OrderedSplitRead.lean#L33) and [their computation](OrderedSplitParts.lean#L44) | `ordered_split_trace`, `ordered_split_pair`, `ordered_split_coordinates` |

* The [import audit](ordered-imports.json) covered 310 local modules and 4,844 loaded modules. Elaboration used `TurnAdjoint`, `GrowthModel` and `Lean`. It loaded no Mathlib modules.
* The [combined audit](ordered-audit.json) covers 1,117 named theorems, five generated proofs, 71 explicit definitions and 16 generated match definitions. Each has an empty axiom list. It replayed 15,233 declarations containing 11,448 proofs in a fresh Lean kernel environment, with zero imported modules and trust level zero. Including regenerated recursors the kernel checked 15,485 declarations. A deliberately corrupted proof was rejected. The [closure index](ordered-closure.json) records every submitted declaration. The replay contains no axiom declarations or quotient primitive.
* The 111 new general theorems use 3,921 declarations outside the two field-model namespaces. The cycle equivalence uses 3,199 and the combined reproduction theorem uses 3,382. The closed example has a separate closure of 5,811 declarations including the constructed model.
* For each of the 11,448 proofs, the runner checks a verified bit and a unit label reached at step one and present in every nonempty radially closed fixed state. It checks these on the constructed table, the countable complex model and universally under `WholeComparison`. The recording rule uses the proof. Membership of \(A\to B\) supplies neither \(A\) nor a proof of \(B\) in isolation. All results still rely on Lean's type theory and kernel.

### Rechecking

Run these commands in this directory with the pinned Lean 4.29.1 toolchain and sibling verification directories available. The archive includes the local sources and reports. The runner reads the local Lean sources directly. The upstream compiled imports and toolchain are separate dependencies.

```sh
python3 -B run_ordered.py --save
python3 -B ordered_imports.py --save
python3 -B ordered_inventory.py
python3 -B ordered_closure.py --save
```
