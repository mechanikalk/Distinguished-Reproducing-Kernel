# Selecting one kernel equation from the formal datum

The [selection theorem](RHShearSelection.lean#L52) takes a single premise, `Concise.ContactInput.datum Q`. The [observation theorem](RHShearClosure.lean#L25) describes exactly which two tables pass the existing test for every admissible unit. All 17 modules in this extension contain theorems only. The input, observation rule and contact operations are unchanged.

## What the equation means

Write $T=\operatorname{ContactLevel}(Q)$. This [normalization](RHBareInput.lean#L22) keeps the presentation with a diagonal contact. When the input has no diagonal contact it uses the opposite column. Write $S(x,y)$ for the opposite of $T$, obtained by replacing $y$ with an additive opposite. The sum and the blank row are relations on the original points.

Use one operation $D_{xy}$ on points. On input $p$, find the [contact product](RHBareInput.lean#L29) of $x,y$ acting on $p$ and add the result to $p$. All intermediate points are existentially bound. Put $C_{xy}=D_{xy}\circ D_{xy}\circ D_{xy}$. The [geometric calculation](RHShearCubic.lean#L48) proves that $C$ gives precisely the answers of the area comparison at every pair and every input. The proof also gives existence and uniqueness up to equality of rows.

In scalar notation the common equation is

$$
a=(1+r)^3 b,\qquad r=\langle x,y\rangle .
$$

The [two readings](RHShearTables.lean#L25) have a common unit $i$ satisfying $T(i,i)$. The forward reading sets $b=i$. For the other reading, oppose the first argument and run the equation backwards with output $i$. The blank applies at the pole. Concretely, with $0$ denoting a blank row,

$$
\begin{aligned}
K(x,y,z)&\iff C_{xy}(i,z),\\
L(x,y,z)&\iff (T(x,y)\land z\sim 0)
 \ \lor\ (\neg T(x,y)\land C_{-x,y}(z,i)).
\end{aligned}
$$

Thus the scalar formulas read $K=(1+r)^3 i$ and $(1-r)^3 L=i$ for $r\ne 1$, with $L=0$ at $r=1$. The relation $C_{-x,y}$ in Lean quantifies over a blank and an opposite of $x$. The [constructed model](RHRivalClosure.lean#L60) realizes this scalar notation. The new proof works directly on relations without a supplied scalar interpretation.

## Why one local comparison matters

The [input implication](RHShearDatum.lean#L34) supplies a unit $e$ with distinct names on its axis, a perpendicular motion taking some $f$ to $e$, and exact return of the raw readings. In the [return test](RHShearCycle.lean#L23), the two orders of a comparison furnish a new cell. Reading that cell must reproduce the contact and every possible reported value. The statement is entrywise.

The motion gives two perpendicular directions. At the single cell $(e,f)$, on the single input $p=e$, the datum also supplies this equivalence for every proposed output $z$.

* Some comparison with a live initial minor gives $z$.
* Every comparison gives $z$, including those for which the initial minor vanishes.

The word “single” refers to the cell and input. The probes and columns in the second test vary over the entire state. The change fixes $e$ and sends $f$ to $f+e$, a shear. [Perpendicularity forces its multiplier to be the identity](RHShearInvariance.lean#L24). The [area proof](RHShearInvariance.lean#L37) then gives equal minors before and after the shear. This supplies the [local equivalence](RHShearInvariance.lean#L58) without invoking a cubic law or a selected kernel.

The converse starts with the same tests and has three steps.

1. [Existence of addition](RHShearIdentity.lean#L49) follows from both directions of the comparison. In the universal implication, any proposed column supplies a compatible sum. Use it to prove the identity answer. The reverse implication supplies an actual witness, so the comparison cannot pass vacuously. [Interchanging the probes](RHShearOpposite.lean#L23) then supplies an opposite of $e$.
2. If a row is silent in both directions but has a contact with $k$, the comparison of $(f,u)$ against $(e,k)$ changes a zero minor into the identity on $e$. This contradicts [agreement](RHShearOpposite.lean#L51). The [separation proof](RHShearRank.lean#L73) upgrades this fact to arbitrary rows. Equality of the two readings determines the whole row.
3. With those results in hand, [point recognition, absence of a diagonal in the opposite presentation, the four-cycle and existence of the solution pair are equivalent](RHShearCriterion.lean#L69). The [adjoint proof](RHShearCycle.lean#L61) gives a skew-adjoint turn and a self-adjoint square acting as negation. The recovered plane gives the cubic because the initial tilt contributes one factor to area and the two changed columns each contribute another [in the determinant calculation](RHChartArea.lean#L66).

The [full equivalence](RHShearDatum.lean#L85) accounts for the input sign and exact names too. The input is one of $T,S$. These presentations are distinct and normalizing $S$ returns $T$ entrywise. In the presence of the other tests this is equivalent to [the opposite having no diagonal contact](RHShearDatum.lean#L59). Either presentation recovers the entire family of marked solutions. Any relation on these points with the same family and the formal datum must be one of these two presentations.

## Which choices remain

The [unit theorem](RHShearUnits.lean#L25) identifies the admissible units with a single orbit of motions preserving both tables. Two different unit rows can produce different named graphs. For a fixed unit the observation test determines every entry of both graphs.

Allow two independent proposed multipliers $u,v$ and two independent degree names $a,d$ in the project's power construction. For every admissible unit $i$, [the joint test](RHShearScale.lean#L46) holds exactly when

$$
u\sim i,\quad v\sim i,\quad a\sim(i+i)+i,\quad d\sim(i+i)+i .
$$

Here $\sim$ means equality of contact rows. On an axis with distinct names these are literal equalities. The formal datum supplies such an axis. The ability to move the evaluating point does not allow a free rescaling at that point.

## Two checks on the conjunction

* The [four-coordinate Hermitian example](RHShearControls.lean#L32) passes exact reading return, point recognition, the cycle and perpendicular motion. Every incoming perpendicular mark fails the shear comparison.
* The [split bilinear plane](RHShearControls.lean#L92) passes exact reading return and even the [global comparison](RHShearControls.lean#L56). A point contacts its own opposite. Point recognition and the required cycle both fail.

## Scope and verification

The proved starting point is the archived formal datum on $Q$. The observation test specifies what counts as a kernel solution. The argument does not infer that full datum from the shorter point identity or from a verbal statement about return. It does not assert uniqueness of the carrier or identify a field with an external number system.

The [closed instance](RHShearClosure.lean#L56) uses the earlier internally constructed model. It records the datum, the return equivalence, the observation and unit theorems, and the membership rule in the solution. Recording uses a proof of the proposition. The axiom audit inspects that proof independently.

The [audit](audit/check_shear.py) checked all 55 new theorems. It replayed 7,083 declarations in an empty Lean kernel, with 80 additional generated recursors, and checked 5,436 complete theorem statements. It rejected both corrupted proof controls. There were no axiom declarations, no Mathlib dependencies and no proof holes in the replay. The audit checks the proposition inputs and intermediate dependencies, including the separation of the comparison and rank proofs from the selected pair. The [inventory](verification/shear/inventory.tsv) gives the direct dependencies and the [report](verification/shear/totals.json) gives the replay groups and source hashes.

Run `python3 -B audit/check_shear.py --inventory` to inspect the saved evidence. Run `python3 -B audit/check_shear.py` for a fresh replay under the serial memory guard.
