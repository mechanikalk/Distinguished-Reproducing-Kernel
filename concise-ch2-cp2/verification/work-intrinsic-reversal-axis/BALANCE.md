# Return under the sum of two section projections

The original two-turn comparison can be approached to every positive resolution on one marked slice. The construction uses the compact cubic, positive reproduction and uniqueness of the nonempty radial fixed state. It never takes a complex unit, a root operation, a limit selection function or a list of possible geometries as data. A model in the same development demonstrates that the last step to equality requires more information.

## What the two adjoints have to reproduce

Fix the self-adjoint exchange \(H(a,b)=(b,a)\) and the skew-adjoint rotation \(R(a,b)=(-b,a)\), recovered from [compact zeros and negative poles](RayAxes.lean#L61). Write \(1\) for the constant-row label, represented by the first mark. The target is
\[
 K(x,Hx)=K(Rx,Hx)=K(R^2x,Hx).
\]
The first argument changes and the reference stays fixed. Under ordinary return, the shared label must be \(1\). The earlier [criterion](RayRetain.lean#L60) reads this as zero projective spread. Existence away from the origin gives a [common homogeneous quarter-turn](RayModels.lean#L25). The distinction between the two homogeneous adjoint conventions remains as in the [block calculations](../work-intrinsic-product-cycle/CycleForms.lean#L23).

In this extension the calculation uses the project's [involutive field interface](../work-field-witness/ClaudeField.lean#L10) and its compact plane. The interface includes field laws, decidability of equality in Prop, anisotropy and closure of sums of two norms. These are hypotheses of the general results. The three example theorems construct their own instances. Write \(a\preceq b\) when \(b-a\) is a [represented norm](BalanceCone.lean#L19), i.e. \(b-a=zz^\dagger\) for some \(z\). This comparison is read from the incidence axis and permits incomparable elements.

## An iteration made of kernel sections

Let \(A=k_o\) and \(B=k_v\). Write \(d=K(v,v)=(1+h(v,v))^3\) for the scalar diagonal and \(q=d^{-1}\). The [Gram matrix](BalanceResponse.lean#L13) and the [sum of the orthogonal projections onto the two sections](BalanceGram.lean#L25) in coefficient coordinates are
\[
 G=\begin{pmatrix}1&1\\1&d\end{pmatrix},
 \qquad S=P_A+P_B=\begin{pmatrix}1&1\\q&1\end{pmatrix}.
\]
The projections need only the **raw** diagonal. The shifted operator \(T=S-I\) is self-adjoint for \(G\) and \(T^2=qI\). At the origin the two sections coincide. The proofs use the possibly degenerate Gram form and explicitly check nonzero denominators when a response is read.

A [dyadic power](BalancePower.lean#L39) is \(S^{2^n}=a_n I+c_nT\). Both first coordinates of its two columns are nonzero. Read their slopes as
\[
 L_n=q c_n/a_n,\qquad U_n=a_n/c_n.
\]
[Doubling](BalanceColumns.lean#L79) gives \(L_0=q,\ U_0=1\) and
\[
 U_{n+1}=(U_n+L_n)/2,\qquad L_{n+1}=q/U_{n+1}.
\]
Thus the arithmetic and harmonic means follow from the two projection columns. Both slopes remain in the norm cone. The [nesting estimate](BalanceNesting.lean#L60) proves
\[
 L_n\preceq L_{n+1}\preceq U_{n+1}\preceq U_n,\qquad
 2(U_{n+1}-L_{n+1})\preceq U_n-L_n .
\]

For example, at the first mark \(d=8\). The entries below were computed by exact rational iteration, with the last two rows rounded.

| Applications of \(S\) | \(L\) | \(U\) |
| ---: | ---: | ---: |
| 1 | \(1/8\) | \(1\) |
| 2 | \(2/9\) | \(9/16\) |
| 4 | \(36/113\) | \(113/288\) |
| 16 | 0.353548210 | 0.353558571 |
| 32 | 0.35355339056 | 0.35355339063 |

The product \(dU_nL_n=1\) is exact at **every finite stage**. In the [original reproducing sum](BalanceDesign.lean#L37), use
\[
 d\,[K(x,v)U_n]\,[L_n K(v,y)]=K(x,v)K(v,y).
\]
Every summand is unchanged even if the number of doublings differs from point to point. This proves that these factorizations give exactly the same output on every old comparison. It does not prove that the individual factors must converge to a scalar in the carrier.

## What follows without taking a limit

[Positive reproduction](../work-intrinsic-phase-growth/GrowthSelection.lean#L13) means a positive finite chart average reproduces the actual compact table on all pairs. The earlier moment proof supplies a scalar moved by the involution. Its skew difference and a [calculation with one diagonal](BalanceSkew.lean#L23) give a point \(v\) and a skew \(k\) with \(kk^\dagger=d\). This pair is fixed before a resolution is chosen.

Set \(i_n=k L_n\), \(x_n=(1,-i_n)\). The first coefficient remains one, so an approach to the origin cannot account for the result. At each finite stage the [mixed ordered products](BalanceSkew.lean#L47) agree for every pair of directions. The [three readings](BalanceTurn.lean#L31) are
\[
 1,\qquad b_n=(1+E_n)^3,\qquad 1,
 \qquad E_n=1-i_n i_n^\dagger.
\]
The [error estimate](BalanceApprox.lean#L23) is
\[
 0\preceq b_n-1\preceq(2^3-1)d(U_n-L_n).
\]
[Radial uniqueness](../work-intrinsic-comparison-range/RangeUnique.lean#L39) bounds every norm by a natural mark, including norms of inverses. It converts the estimate to an [eventual guarantee](BalanceApprox.lean#L60) for every given nonzero represented tolerance. All sufficiently late stages meet that tolerance on the same sequence.

Consequently [every nonzero excess can be strictly improved](BalanceAttain.lean#L52) among actual middle labels on this slice with the first and last labels fixed at \(1\). [Any minimal such label](BalanceAttain.lean#L76) must give equality and the desired central phase. The proofs do not assume a total ordering or that a minimum is attained.

## Two ways to ask for an exact result

**A response unchanged after one step.** Take the ratio
\[
 p(w)=\frac{\langle Tw,w\rangle_G}{\langle w,w\rangle_G}.
\]
When the norms of \(w\) and \(Sw\) are nonzero, \(p(Sw)=p(w)\) forces \(p(w)^2=q\). Conversely any self-adjoint square root of \(q\) supplies [such a response](BalanceResponse.lean#L62), with a sign handled separately if the sections coincide. The [selection theorem](BalanceSelection.lean#L42) proves the following equivalence for the project’s field models.

* The field with its involution is a complexification over its fixed field in the sense of [`ComplexOverFixed`](../work-intrinsic-phase-growth/GrowthCoordinates.lean).
* The compact table has positive reproduction **and** for each origin–point section pair there is at least one unchanged response.

This equivalence does not require radial uniqueness. Existence of the unchanged responses is a substantive condition. It has not been inferred from positive reproduction alone.

**One reading between the two columns at every resolution.** For a fixed section, every finite list of initial intervals has an [internal witness](BalanceChart.lean#L50). With radial uniqueness, a scalar \(p\) lies in all the intervals exactly when \(p\) is a represented norm and \(dp^2=1\). Such a reading is [unique](BalanceChart.lean#L56). For the single point selected by the skew difference, [one meeting](BalanceSkew.lean#L56) already gives \(i=kp\), \(i^2=-1\), \(i^\dagger=-i\), all the mixed products, and the exact comparison test. A common reading at every section is equivalent to [each represented norm having a square root in the norm cone](BalanceProbe.lean#L58).

Here a meeting asks for more than an unchanged response. The latter only requires a self-adjoint scalar. A self-adjoint scalar need not itself be a represented norm.

## Model checks

All three [example theorems](BalanceModels.lean) are closed under the kernel audit. Each model has unique nonempty radial closure within its table and positive reproduction.

| Model | Exact phase | A single reading between the columns at every resolution, for every section |
| --- | --- | --- |
| [Twisted field](BalanceModels.lean#L60) | No. Every positive tolerance can be met. | Impossible, since it would give the phase |
| [Standard complexification of the Pythagorean tower](BalanceModels.lean#L42) | Yes | Fails already at the first mark |
| [Countable complexification of the ordered line](BalanceModels.lean#L25) | Yes | Exists uniquely |

At the first mark \(d=8\). In the second model a norm \(p\) is a ground square \(t^2\). The equation \(8p^2=1\) would give \((2t)^4=2\). [The ground obstruction](BalanceGround.lean#L44) rules this out. The ordered example [constructs the positive sign](BalanceEuclid.lean#L13) for every diagonal. The distinction holds even among models with the complex unit. A real field with the identity involution already fails the positive cubic reproduction hypothesis by the [moved scalar calculation](../work-intrinsic-design/DesignMoment.lean).

## What is still open

The choice to iterate the sum of the two section projections is motivated by the [normalized origin comparison](../../Concise/RadialLogReadouts.lean#L61). The paper's [analytic closure clause](../../../v2/papers/distinguished-reproducing-kernel/tex/main.tex#L335) asks for common values for allowed presentations of the same event. It requires the identification of those presentations independently of the equality of their limits. The algebra here certifies equality of the **products** for every pair and every finite stage. A proof that the original datum also admits or retains the separate factors as observables would supply new information. The twisted model precludes a derivation of simultaneous exact return from these product identities, positive reproduction, retained history and radial uniqueness alone.

The new results concern algebraic models of the given compact cubic. They leave the passage from primitive relational return to the field and reproduction laws, analytic completion and global uniqueness of the CH²/CP² geometry open. No classification by families was used.

## Assumptions and verification

The [elaborated inventory](balance-propositions.md) includes every local statement and its source line. The 22 new modules add 96 theorem statements and 11 definitions. The definitions have the following roles.

| Definitions | What they describe |
| --- | --- |
| [`secGram`, `stepSum`, `stepShift`](BalanceGram.lean#L13) | The form and two operators in two section coordinates |
| [`stepIter`, `coeffs`](BalancePower.lean#L14) | Ordinary iteration and its doubling coefficients |
| [`limitsAt`](BalanceColumns.lean#L23), [`invDiag`](BalanceChart.lean#L22) | The two finite slopes and the reciprocal compact diagonal |
| [`mark`](BalanceArch.lean#L19), [`Cone`](BalanceCone.lean#L19) | Natural marks and represented norms, both related to the incidence calculations |
| [`Between`](BalanceError.lean#L67), [`Replies`](BalanceAttain.lean#L22) | A candidate meets all intervals, or a middle label is actually realized on the slice |

These definitions assert no existence of their own. In particular `Between` occurs as a hypothesis in `one_meeting`, and in both directions of `chart_meet`. Its existence is proved for the ordered example and refuted at one point of the ground example.

The combined [machine audit](balance-audit.json) and [replay log](balance-replay.log) cover 409 named theorems and 19 definitions across 117 local modules. The kernel rechecked **10,705** proofs among **14,671** declarations in an initially empty environment at trust level zero. It rejected a deliberately corrupted proof and found no axiom dependencies, quotient primitives or Mathlib dependencies. The separate check of the approximation theorem's **3,738** dependencies excludes the exact selection results and model witnesses specified in [the runner](run_balance.py). The previous 59 native ray theorems retain their separate check excluding both field-model namespaces.

Both membership checks were repeated for every proof in the replayed closure, on the constructed table, on the countable complex model and under the universal `WholeComparison` hypothesis. The [recording rule](../work-intrinsic-comparison-range/RangeReturn.lean#L40) takes the checked proof of its proposition. Its receipt keeps all hypotheses of that theorem. It cannot independently discharge an unproved premise or establish Lean's own checking rules.

The source archive contains local modules, inventory and verification files. To reproduce the result in the independent checkout with its pinned sibling packages and Lean 4.29.1 toolchain, run

```sh
python3 -B run_balance.py --inventory
python3 -B run_balance.py --save
python3 -B balance_inventory.py
```
