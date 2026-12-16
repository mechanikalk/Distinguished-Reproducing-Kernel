# Joint return results and the remaining datum bridge

September 20, 2026. The new joint Lean argument uses exact reproduction,
stationarity, nonzero phase response, the maintained real metric, quadratic
generation and actual channel containment together. It removes **positive
periodicity** and **complete horizontal cyclic exhaustion** from the premises
of this stronger route. Both are now conclusions under the construction
conditions below. The unrestricted implication from the full DRK datum to
C5–C7 remains open.

**September 21 correction:** the channel-containment hypothesis below is an
optional sufficient route, not a DRK requirement or a mandatory remaining
obligation. It must not restrict all Σ′ content. The
[actual response theorem](produced-response.md) now retains that content and
proves zero kernel variation with renewed admission throughout recursion.

Implementation: [MetricReturn.lean](../../Drk/Papers/NoFreeParameters/MetricReturn.lean),
especially `joint_consequences_of_branch`. It reuses the established
whole-state response, return-balance and quadratic-algebra results.

## Recursive correction

The author's subsequent clarification requires both output-to-input feedback
and the mutual response constraints to participate in one proof. The
[recursive development](recursive-closure.md) now transports the actual
variation through every produced state and imposes the coupled balance at
every return. A later failure excludes the original variation. It supplies
an additional route to exhaustion without one-step increment containment.
The single-event theorem below remains valid within its stated scope.

The [source section-state calculation](section-recursion-calculation.md) now
shows why that recursive route does not yet close the bridge: the section
projection fixes every admitted state and variation, making every later
coupled test equal to its initial value. This is specific to that proposed
action, not an impossibility result for full DRK.

## What the conjunction now proves

| Result | How it follows |
| --- | --- |
| Zero derivative of the returned kernel | Exact reproduction on the admitted open chart. |
| Horizontal/real-phase cancellation | Differentiate the verified two-input formula for that same returned kernel. |
| Nonzero horizontal generator response Q·u | Its contribution balances a nonzero phase contribution, and the calculated horizontal derivative is identified with Q·u. |
| Q²=−ω²I, ω>0, and A≃ℂ | The generated real algebra is quadratic; its actual scalar action preserves the real metric and has nonzero response. No positive period or complex structure is assumed. |
| Both Euler half-returns, positive full return and least period 2π/ω | Apply the earlier exponential results to the derived complex algebra. |
| Complete horizontal exhaustion E=A·u | The metric-preserving derivative of the actual whole-state update cannot discard admitted directions. Its state increments lie in the finite generated channel. |
| Complex dimension of E is one | Combine the derived scalar field with the derived cyclic exhaustion. The scalar action extends the existing real action. |

The horizontal space E and whole-state chart F are **separate types**. A real
linear isometric embedding identifies horizontal variations inside F. The
phase input has type ℝ. The proof does not impose a complex scalar action on
the real phase line or identify that line with E.

## Why the metric supplies the scalar period

Write the relation supplied by quadratic generation as Q²=aI+bQ. For the
existing A-action on the real inner-product space E, the actual exponential
flow is exp(tQ)·v. Its derivative at zero is Q·v. A constant norm near zero
therefore gives

\[
\langle v,Qv\rangle=0\qquad\text{for every }v\in E.
\]

Apply this at u, Qu and u+Qu. The resulting equations are

\[
b\|Qu\|^2=0,\qquad a\|u\|^2+\|Qu\|^2=0.
\]

Since Qu≠0, they force b=0 and a<0. Thus ω=√(−a)>0 and
Q²=−ω²I. The previously proved algebra construction and exponential formulas
then give the positive period and Euler half-return. Periodicity is a result
of these joint conditions, rather than an additional return assumption.

## Why the metric supplies exhaustion

Let L=A·u be the generated real channel and let ι:E→F identify horizontal
variations in the whole-state chart. The state-level condition is that,
for every v∈E, sufficiently small increments

\[
f(s+t\iota v)-f(s)
\]

of the **actual produced-state map** lie in ι(L). Differentiability puts the
same derivative's image in that channel. Local distance preservation makes
the derivative injective. Since A is finite-dimensional, so is L; an
injective response from E into L⊆E forces E=L. Cyclic exhaustion is not
assumed separately.

This condition uses the complete horizontal chart E, not a conveniently
selected part of it. Its identification as the complete admitted horizontal
response is part of the construction obligation.

## Inputs of this optional sufficient route

The proof does not replace these inputs with structure fields named “DRK,”
or establish their necessity for every possible datum argument:

1. **The intrinsic quadratic generator:** A=ℝ[Q] and dimℝ A=2. The metric
   fixes its quadratic coefficients; it has not yet been shown to force
   two-dimensional generation in the first place.
2. **The common response realization:** the differentiable whole-state
   chart, its complete horizontal embedding, the verified joint return
   formula and Q·u identification, and preservation of the maintained metric
   by both the actual update and this scalar flow. A single exact return
   does not itself identify all intermediate scalar motions.
3. **Nonzero real-phase contribution:** the contribution through the joint
   return formula must be nonzero. A nonzero phase tangent alone can be
   killed by that formula. Nonzero K has not yet supplied this intrinsic
   contribution without additional representation hypotheses.
4. **Channel containment for this lemma:** its stated increments land in A·u.
   This sufficient hypothesis is not a datum requirement. Extra state content
   may remain in Σ′; having one produced state does not give this containment.

C6's canonicity and the **vertical** exhaustion V=L_R also remain to be
established for that same realization. The new exhaustion theorem concerns
the complete horizontal response, not the entire C7 statement.

The existing fixed-measure theorem remains available: an alternative scalar
normalization cannot reproduce the same nonzero kernel with the same measure
unless its factor is one. It does not yet supply quadratic generation or
channel containment. The frequency normalization above changes the return
parameter; it does not rescale K, its metric or its measure.

The full `JointResponse.Requirements.NecessityTarget` has not been proved.
This theorem remains available if a justified boundary construction meets its
inputs; proving its particular state-containment input is not a required path
to that target.
