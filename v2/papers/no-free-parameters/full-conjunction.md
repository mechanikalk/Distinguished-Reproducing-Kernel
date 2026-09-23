# Full-conjunction attempt

September 22, 2026. The author asks to try all the requirements together in
Lean, with C7 as their proposed conclusion. The new
[ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean)
records that target and connects the existing analytic results on one
reproductive history. The recursive proof now also derives response exhaustion
in the existing finite-channel model, with C7 as a result rather than an input.
Its channel/action hypotheses still require an intrinsic DRK derivation before
the unrestricted geometric necessity claim is proved.

## The combined calculation

`joint_recursive_consequences` uses one proposal, admitted domain, reproductive
branch, analytic presentation, and horizontal/phase return formula. It
differentiates the same produced-state update at every recursive event. The
represented kernel is the maintained kernel of that proposal, and its actual
returned component is identified with the Gram return of `a I + b Q`.
The flow, its generator, and the nonzero balanced response use that same Q.

The theorem proves simultaneously, at every return:

- The actual output is the same K paired with the next produced state.
- The prescribed analytic presentations have that same stable pair as limit.
- The full pair response is `(0,w)` and w remains an admitted next-input
  variation, with its norm preserved.
- The horizontal and real-phase contributions cancel on that actual variation.
- The nonzero phase contribution forces a nonzero horizontal generator response.
- The scalar conclusions below hold for that event's generator and coefficients.

From the maintained-kernel flow, the theorem derives `Q* = -Q`. For `b ≠ 0`,
exact mixed return and nonzero balanced response then give

\[
Q^2=-\omega^2I,\qquad \omega>0,\qquad a^2+\omega^2b^2=1.
\]

The new algebra calculation constructs the homomorphism

\[
f:\mathbb C\longrightarrow\operatorname{End}(H),\qquad
f(x+iy)=xI+y\omega^{-1}Q.
\]

It proves that its range is exactly \(\mathbb R[I,Q]\). Its injectivity then
gives **real dimension two as a conclusion**, without a finite-dimensional
ambient response hypothesis. Naturality of the actual exponential gives

\[
e^{tQ}=\cos(t\omega)I+\sin(t\omega)\omega^{-1}Q,
\qquad e^{(\pi/\omega)Q}+I=0,
\qquad e^{(2\pi/\omega)Q}=I.
\]

This removes the supplied algebra-dimension and periodicity premises from this
scalar route. It does not identify the representation space H with a single
orbit of its scalar algebra.

`normalization_at_every_return` also applies the fixed-measure theorem to the
actual returned kernel at every event of the same history: if a nonzero scalar
multiple also reproduces under that prescribed measure, its scalar is one.
No replacement measure or post-return normalization is introduced.

## Exact remaining proof obligation

`C7FromFullConjunction` states the requested target on one realization R:

\[
D(R)\land C1(R)\land\cdots\land C6(R)
\land\text{established consequences}(R)\Longrightarrow C7(R).
\]

This is a definition of the open proof obligation, not a theorem or a new
definition of C7. C7 still includes the geometric equalities

\[
V_K=L_K,\qquad E_K=\mathcal S_Ku_K.
\]

The current `JointResponse.Requirements` stores C3 and C6 as predicates; it
does not yet encode their intrinsic-construction content in a form that
derives the complete boundary response. Likewise, `ClosureProposal` does not
encode the full co-determination datum. Merely conjoining those predicates
cannot supply their missing mathematical interpretation.

The concrete combined theorem therefore keeps its realization inputs visible:
the actual horizontal/phase formula and derivatives, the kernel-preserving
flow, the two-term Gram formula, the identification of Q u with the transported
horizontal variation, and its nonzero phase contribution. These are inputs of
this calculation, not new requirements imposed on every DRK realization.
Their intrinsic origin and the complete vertical/horizontal response must be
derived or calculated for the intended construction before the full C7 target
is discharged.

No channel containment, cyclicity, response rank, or later rejection of
additional Σ′ content is assumed. The new result is not a counterexample to
the proposed full implication, nor a proof of CH² selection.

## Contradiction target: one witness per excluded realization

The author's quantifier correction is that failure of C7 need only force
**one admissible boundary direction with a reproduction defect**. It is not
necessary to calculate a separate defect for every extra direction.

Write J(R) for the full conjunction on the same realization and B_R(v) for
its actual admissible boundary directions. Schematically, the open target is

\[
\forall R,\quad J(R)\land\neg C7(R)
\Longrightarrow \exists v,\ B_R(v)\land\operatorname{defect}_R(v)\ne0.
\]

The defect must be one that the same datum requires to vanish. Its witness
may involve a combination of directions or a later recursive return. One
such witness contradicts exact reproduction or the corresponding established
return constraint, regardless of how other directions behave. The universal
quantifier ranges over the realizations being excluded, not over their
individual extra directions. An arbitrary inadmissible perturbation does
not provide this contradiction.

The existing `future_failure_excludes_variation` and
`not_returns_of_defect_ne_zero` already provide the respective final
contradiction steps. The former concerns a transported admitted variation;
the latter concerns a kernel-pair defect. Their witnesses must be obtained
from the actual joint construction. The existential witness implication
above remains open and is not added as a datum requirement or asserted as
a proved consequence. Earlier lemmas requiring detection of every
off-channel direction remain optional sufficient tools.

## Attempt to prove the existential witness

The next Lean calculation proves an exact criterion for this route. For the
same skew-adjoint generator Q and mixed return T=aI+bQ, with b≠0,

\[
\exists z,w:\ \Delta_T(z,w)\ne0
\quad\Longleftrightarrow\quad
Q^2\ne\frac{a^2-1}{b^2}I.
\]

In particular, **one** vector v with

\[
Q^2v\ne\frac{a^2-1}{b^2}v
\]

produces a kernel-pair defect. It need not be an eigenvector, and no failure
on every additional direction is required. These are
`exists_defect_iff_quadratic_failure` and
`exists_defect_of_one_quadratic_failure` in
[ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean).
The vector in this theorem lies in the represented Hilbert space; identifying
it with a direction supplied by the actual boundary construction is not
silently assumed.

The combined scalar conclusions also prove
`no_kernel_defect_of_scalar_conclusions`:

\[
\Delta_T(z,w)=(a^2+\omega^2b^2-1)K(z,w)=0
\]

for every pair. Thus the missing contradiction step is specifically to derive
failure of this same quadratic identity from failure of C7 and the intrinsic
boundary construction. The scalar calculation alone does not provide that
step. Another route could contradict a different necessary clause of the
joint datum; the quadratic criterion does not rule that out.

The source's *No External Multiplicity* paragraph asserts that retaining two
response channels violates single produced-state absorption. It supplies no
calculation making the quadratic identity fail. Having one produced state
does not itself forbid several components in that state, as the pair-valued
datum and the author's Σ′ clarification require us to retain. This paragraph
therefore does not complete the requested witness proof.

**Outcome:** the existential kernel-defect criterion is now proved, but its
antecedent has not been derived from non-C7 under the full datum. C7 and CH²
selection remain open. No new datum requirement, projection, boundary-rank
assumption, or witness assumption has been introduced.

## Direct implication in the existing finite-channel model

The next step is now isolated as `JointResponse.kernel_defect_of_not_c7` in
[JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean).
It uses the existing exhaustion formulation `R.C7 := R.admitted = R.absorber`
and the same hypotheses as `exhaustion_of_kernel_return`: the absorber is
finite-dimensional and the candidate's returned boundary response T maps
the admitted response into that absorber. Under those hypotheses it proves

\[
\neg C7(R)\Longrightarrow\exists z,w:\Delta_T(z,w)\ne0.
\]

**Proof.** Suppose no such pair exists. All kernel comparisons are then
preserved, so T preserves the represented norm. Its restriction maps the
admitted response injectively into the finite-dimensional absorber. Since
the absorber is already a subspace of the admitted response, their dimensions
force equality, contradicting non-C7. Hence a kernel-defect witness exists.

This proof does not assume exact reproduction, re-establish the full joint
datum, use a two-term return formula, or require failure on every additional
direction. Its channel-containment hypothesis is inherited from the existing
conditional response theorem. That hypothesis has **not** been proved for
the intrinsic DRK boundary action; it is not added as a new datum requirement
or imposed on all Σ′ content. Accordingly, this is a proved direct implication
for that response model, not an unconditional proof of the full geometric C7
claim. The scalar and vertical components of the full C7 still require their
stated interpretation.

`JointResponseChecks.lean` exercises this theorem on a map from a
two-dimensional complex response into its first coordinate line. The test
verifies non-C7 and obtains a nonzero kernel-pair defect. That map is an
example testing the theorem, not a proposed intrinsic DRK action.

The [candidate application](c7-selection.md) extends this implication to
every complex response count n−1 with n≥3 under the same hypotheses. It also
checks the available phase map: nonzero scalar transport maps the full
response into the absorber **if and only if C7 already holds**. The phase
formula therefore does not independently discharge containment on an excluded
candidate. Class-wide applicability and the real vertical cases remain open.

## Recursive proof connection

The author's latest correction concerns using the proved contradiction lemma
inside the existing recursive development. That connection was absent:
`RecursiveJoint` used the older future-detection criterion, while the new
non-C7 defect lemma remained separate. Four statements in `ConjunctiveReturn`
now connect the results.

1. `kernel_defect_zero_at_recursive_return` starts from the actual output
   of the same proposal at Σₙ, obtained using `orbit_output`. It identifies
   that returned kernel with the candidate's Gram formula at Σₙ and derives
   Δₙ=0. A separate zero-defect assumption is not supplied.
2. `c7_at_every_recursive_return` assumes non-C7 only locally in its proof
   by contradiction. It calls `kernel_defect_of_not_c7` on the response and
   return map at that same Σₙ, obtains Δₙ≠0, and contradicts step 1. Its
   conclusion is C7 at every actual recursive return.
3. `recursive_scalar_conclusions_with_c7` also consumes the scalar output
   of the existing `joint_recursive_consequences` directly. Its already
   proved zero-defect consequence closes the same contradiction. It returns
   the scalar conclusions, zero defect and C7 together for every n.
4. `recursive_c7_and_renewed_response` couples the resulting C7 with the
   actual pair output and the complete Σ′ response. The transported variation
   is admitted at Σₙ₊₁, and C7 is derived there as well. The next state is
   the produced state, not a separately chosen state or a reset response.

The dependence is

\[
\text{same admitted recursive output}
\Longrightarrow \Delta_n=0,
\qquad
\neg C7_n\Longrightarrow\Delta_n\ne0,
\qquad
\therefore C7_n.
\]

The second arrow here uses the **same hypotheses as the proved conditional
defect lemma**: the finite absorber and containment of that event's returned
boundary response in it. No C7 premise occurs in the new connector theorems.
Those remaining construction hypotheses are not erased by using the theorem
recursively, nor are they derived by feeding C7 back into its own proof.
They constrain the identified boundary response, not every component of Σ′.
The unrestricted `C7FromFullConjunction` target remains open until their
intrinsic justification is supplied.

The tests feed the actual scalar output of `joint_recursive_consequences`
into the C7 connector. A second test uses the changing history 0→1→0 and
state-dependent Gram transport U(x). The transported state velocity changes
sign. C7 and renewed response admission are obtained at every event, without
passing a proof of C7 to either connector. These are tests of the theorem
interfaces, not assertions of an intrinsic DRK realization.

## Verification

[ConjunctiveReturnChecks.lean](../../checks/ConjunctiveReturnChecks.lean)
checks the frequency-two algebra and actual Euler return, excludes a real
negative-square root, and instantiates the combined recursive theorem with a
consistent analytic interface. That interface is a test of the theorem, not
an asserted intrinsically generated DRK realization. It also checks that the
recursive scalar conclusions give zero kernel defect and feed the C7
contradiction, and tests renewed admission along a changing history. Fifteen theorem
dependency reports from this file are included in the standard axiom audit.
The existential-witness checks in `ReturnInvariantChecks.lean` cover distinct
squared frequencies and a single nonzero vector annihilated by Q.

The full `make check` run passes: 2919 build jobs, sixteen check files and
262 theorem reports, including the recursive C7 connections, direct non-C7
implication and candidate application checks, all source-integrity checks, and all existing exact
candidate/matrix checks. Only `propext`, `Classical.choice` and `Quot.sound`
occur in the new theorem dependencies. No proof placeholder or custom axiom
was added. The full validation history is recorded in
[verification](../../docs/verification.md).
