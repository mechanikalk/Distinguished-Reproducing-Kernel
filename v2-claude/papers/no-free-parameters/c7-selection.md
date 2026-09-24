# Exhaustion-based selection theorem: C7 included

September 22, 2026: the author directs using the full conjunction to derive
C7. The [combined Lean attempt](full-conjunction.md) derives the scalar
algebra's dimension and Euler return; geometric exhaustion remains open.
The [exact-return invariant](return-invariant.md) is a tool within that joint
argument. It can also exclude a candidate before exhaustion is established.
This note records the existing dimension theorem, which does use C7.

## Applying the defect implication to candidates

September 22 follow-up. `JointResponse.higher_complex_dimension_kernel_defect`
now combines the proved non-C7 implication with the complex-hyperbolic response
count. For the **same represented return map** T it proves

\[
\dim_\mathbb C L=1,\quad \dim_\mathbb C E=n-1,\quad n\ge3,
\quad L\subseteq E,\quad T(E)\subseteq L
\quad\Longrightarrow\quad
\exists z,w:\Delta_T(z,w)\ne0.
\]

Finite dimensionality of the absorber follows from its dimension one; it is
not a further assumption. The response count and the actual map into the
absorber remain explicit inputs. The represented Gram return must be the
kernel return of the candidate under examination before this becomes a DRK
exclusion. No independent projection is substituted for that return.

Checking applicability exposed a precise limitation of the available phase
map. `ResponseData.scalar_containment_iff_c7` proves, for every nonzero complex
scalar c,

\[
(\forall x\in E,\;cx\in L)\quad\Longleftrightarrow\quad E=L.
\]

Indeed, multiplying cx by c⁻¹ recovers x inside L. Consequently a scalar phase
map does **not** establish the channel hypothesis on a non-C7 response. For
that map the hypothesis is already equivalent to C7. This is an applicability
calculation, not a full DRK counterexample or a claim that CH³ satisfies the
joint datum. It rules out treating the existing phase/Gram identity as a proof
of the missing channel condition.

`JointResponseChecks.lean` checks both sides on the same two-dimensional
response: a map into the first coordinate line gives the asserted defect;
scalar multiplication by i preserves the evaluation kernel but fails the
channel-containment hypothesis. Neither map is declared to be the intrinsic
whole-state DRK action.

| Candidate in the source's standard boundary comparison | Geometric response obstruction | Application of the kernel-defect lemma |
| --- | --- | --- |
| Real hyperbolic family | Distinguished vertical response is zero, so the nonzero phase part of C5 fails | This is a separate geometric exclusion; the complex-channel lemma is not used |
| CH¹ | Horizontal response is zero, so the nonzero horizontal part of C5 fails | No nonzero complex absorber embeds in that response; this case is not tested by assuming one |
| CH² | Horizontal complex dimension is one | No exclusion by this dimension test; full DRK existence is not established |
| CHⁿ, n≥3 | Horizontal dimension n−1 exceeds a complex absorber line; horizontal C7 fails | The defect conclusion is now proved for every n≥3 **conditional on the same return's channel containment and kernel identification**; these have not been established for the intrinsic candidate action |
| Quaternionic hyperbolic family | Standard vertical dimension three cannot equal a real line | Full C7 fails in that comparison, but the current complex-horizontal lemma does not cover this real vertical obstruction |
| Octonionic hyperbolic plane | Standard vertical dimension seven cannot equal a real line | Same limitation: a vertical-to-kernel defect argument is not supplied by the horizontal lemma |
| Compact and product stress tests | Complete response and action require their own identification | No universal application of the lemma has been established |

The geometric facts in this table are the manuscript's standard-boundary
comparison, not a proof that every DRK realization carries that boundary.
The new Lean exclusion covers the complex response count under the displayed
hypotheses. It does **not** certify that all candidate spaces failing any part
of full C7 have now been excluded by a calculated kernel defect.

Verification passes: `make check`, 2919 build jobs, sixteen check files and
258 theorem dependency reports, with only the standard mathlib axioms. The
new statements add no axiom or proof placeholder.

## Earlier exhaustion result

September 18, 2026. Author instruction: **“ok put C7 in.”** C7 was restored
explicitly to that theorem; the later direct route does not erase its premises.

The DRK datum remains the foundation. C1–C7 record requirements to derive
and interpret together on its realization. The September 20 author
clarification makes C5–C7 one joint necessity problem; see the
[response target](joint-response-requirements.md). C7 is included explicitly
in the existing conditional selection theorem:

\[
 \text{C7:}\qquad E_{\partial}=\mathcal L_R.
\]

The entire admitted first response is exhausted by the absorber. This is a
hypothesis of this theorem; its derivation from the datum or C1–C6 has not been proved.
Imported manuscripts are unchanged: published FPL already includes C7.

September 20 follow-up: [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean)
now derives C7 from a norm-preserving linear response landing in a
finite-dimensional admitted channel. Exact Gram-kernel return supplies norm
preservation when that response is represented by the same continuous
complex-linear transport on H_K. The whole-state/channel identification remains
open. This adds a conditional route to C7 without replacing the original
dimension theorem below. See the [joint response report](joint-response-requirements.md).

Further September 20 follow-up: the later working manuscript's
[quadratic periodic-return theorem](quadratic-return.md) is now checked.
For A=ℝ[Q] of real dimension two with positive exponential return, Lean derives
A≃ℂ. C7's nonzero cyclic exhaustion E=A u then yields dim_ℂ E=1 for the
whole horizontal response, using the complex action constructed from A.
This supplies a conditional scalar-to-horizontal route without identifying
the real vertical line with the complex horizontal space. The return and
exhaustion premises still need derivation from the datum.

The [joint metric follow-up](joint-datum-results.md) now derives the positive
period and complete horizontal cyclic exhaustion under explicit metric and
actual-channel conditions. Intrinsic quadratic generation, nonzero phase
contribution and identification/containment of the actual response remain
open. Vertical exhaustion V=L_R has not been derived by this horizontal result.

The [recursive correction](recursive-closure.md) now adds a route through
the full reproduced history: every admitted first variation must satisfy
coupled horizontal/phase return constraints after each actual update. If an
off-channel response would violate a later return, it cannot be admitted at
the original state. This gives a conditional exhaustion theorem without
one-step channel containment; calculating that joint recursive exclusion
from the intrinsic datum remains the target.

## Checked dimension consequence

The new Lean module
[Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean) defines
`ResponseData` with admitted and absorber subspaces in one complex vector
space, and the inclusion `absorber ≤ admitted`. Its `C7` predicate is equality
of those two subspaces. `ResponseData.dimension_two` proves:

\[
 \underbrace{E_{\partial}=L}_{\mathrm{C7}},\qquad
 \underbrace{\dim_{\mathbb C}L=1}_{\text{complex-line bridge}},\qquad
 \underbrace{\dim_{\mathbb C}E_{\partial}=n-1}_{\text{response-degree count}}
 \quad\Longrightarrow\quad n=2.
\]

The same assumptions exclude n=1 and n≥3. A concrete one-complex-dimensional
response model satisfies them; a two-complex-dimensional response with a
one-dimensional absorber fails C7. Both cases are checked in
[ExhaustionChecks.lean](../../checks/ExhaustionChecks.lean).

The complex-line hypothesis is deliberately separate from C7. The published
C5 absorber is introduced as a real vertical line. The dimension argument
needs a justified complex response-line interpretation; the new module does
not identify those spaces by fiat or infer complex rank one from real rank one.
Likewise, the response-degree count is an explicit geometric input here.

## Proof status

| Item | Status |
| --- | --- |
| C7 in the exhaustion-based dimension theorem | Included explicitly; not a prerequisite for the direct-invariant route |
| Exhaustion + complex-line rank + CR count imply n=2 | Proved in Lean |
| Quadratic periodic return + nonzero cyclic exhaustion gives a complex horizontal line | Proved in Lean; the return algebra and C7's complete cyclic exhaustion are explicit premises |
| Euler half-return and least positive return period for that generator | Proved in Lean |
| Response-only one-line example | Constructed and checked |
| C7 derived from the DRK datum or C1–C6 | Open |
| C7 from norm preservation and a finite-dimensional admitted channel containing the transported response | Proved in Lean; channel/action identification remains an explicit construction obligation |
| Real vertical absorber connected to the complex response line | Open |
| Full datum-generated CH² realization | Open |
| Classification covering all DRK realizations | Open |
| Full existence and uniqueness theorem | Open; the dimension consequence is conditional |

C7 is a theorem parameter, not a global Lean axiom. The axiom audit checks
all five new theorems for standard mathlib foundations only. No `sorry` or
unproved custom axiom has been introduced.

The [C1–C6 investigation](../../docs/c1-c6-selection.md),
[candidate trials](joint-test.md), and [matrix examples](matrix-examples.md)
remain useful for direct selection. Deriving C7 belongs to the joint C5–C7
investigation; neither that derivation nor a multiplicity count is required
before attempting exclusion through another necessary datum constraint.
