# C5–C7 as joint consequences of the DRK datum

September 20, 2026. Author clarification; this changes the proof target, not
the frozen manuscripts or the status of the existing Lean theorems.

**Full-conjunction attempt (September 22):** C7 is the proposed consequence
of the joint requirements. The [combined Lean calculation](full-conjunction.md)
now derives the generated algebra's real dimension two and actual Euler/periodic
return from the balanced exact mixed return, on the same recursively reproduced
branch. Full intrinsic C3/C6 and geometric boundary exhaustion remain open;
neither is supplied as an extra selection premise.

**September 22 clarification:** the [kernel-defect route](kernel-defect-test.md)
uses the conjunction of all the requirements on one construction. It does
not reduce selection to the latest return invariant in isolation. Direct
exclusion may bypass C7, but it retains all C1–C6 constraints and their mutual
force, including the same metric, measure, responses and recursive admission.
An ordinary canonical reproducing identity is not a pass for this conjunction.

**Active correction (September 21):** [response retained in Σ′](produced-response.md)
now proves the complete actual pair-response set is exactly the actual
produced-state response embedded as (0,w), with renewed admission throughout
recursion. Whole-state cyclicity, channel containment and future detection
are not datum requirements. The conditional routes below are optional tools;
their premises must not be promoted to necessary conditions on Σ′.

**Latest gap audit:** the [joint conjunction test](joint-gap-audit.md) now
retains an extra complex state direction even with quadratic/Euler return,
the actual Euler state update, maintained norm and nonzero horizontal/phase
balance at every recursive event. Its pair response is (0,-v): the direction
belongs to Σ′ and does not change K. These properties do not imply whole-chart
cyclicity, but whole-chart cyclicity has not been identified with C7. The
intrinsic construction must identify the relevant boundary response; surviving
state content alone does not establish an obstruction.

**Follow-up:** [the whole-state response calculation](whole-state-response.md)
now computes the response directly from the actual partial action, connects it
to C1/C2/C4, and proves a state-level criterion for channel containment.
Intrinsic single-channel selection remains the specific open step.

**Stationary-return follow-up:** [the zero-return derivative](return-stationarity.md)
is now an explicit available consequence of exact reproduction. Lean proves
horizontal/phase cancellation for a verified formula for that same return,
and a converse from stationarity throughout a connected chart with an exact
anchor. Identifying the intrinsic, exhaustive response formula remains open.

**Quadratic-return follow-up:** the later working manuscript's
[scalar theorem and Euler corollary](quadratic-return.md) are now checked.
Two-dimensional real generation and positive periodic return give a complex
scalar algebra; nonzero cyclic exhaustion of its entire response gives a
complex line. These premises remain part of the joint datum-derivation target.

**Joint metric follow-up:** [the combined theorem](joint-datum-results.md)
now derives positive periodicity from quadratic generation, nonzero response
and preservation of the real metric. It also derives cyclic exhaustion from
metric preservation and containment of actual horizontal state increments.
The reproductive branch supplies stationarity and balance in that same proof.
Quadratic generation, response/flow identification, nonzero phase contribution
and channel containment are inputs of that particular sufficient theorem.
Its state-containment input is not a newly required consequence of the datum.

**Recursive correction:** [the coupled recursive development](recursive-closure.md)
now connects the produced-state feedback to the horizontal/phase constraints.
The same transported variation must meet the joint return equation at every
subsequent state; later incompatibility excludes it at the original state.
This provides a recursive exhaustion criterion without one-step containment.
The target is joint necessity under recursive reproduction, not independent
proofs of isolated response clauses.

Let D(R) mean that **one realization R satisfies the full DRK datum**, including
joint generation, exact non-projective return, renewed admission, and the
maintained metric and measure. The target is

\[
  D(R)\Longrightarrow C5(R)\land C6(R)\land C7(R).
\]

Each clause is necessary in its own right: failure of any one excludes a
solution. This does not require logical independence between the clauses.
They can constrain the same construction and reinforce one another. A proof
may use any other clause already derived from D; an unproved cycle of
implications among C5–C7 does not establish their necessity.

Nor does this implication alone establish the converse. A response model
satisfying C5–C7 must still realize the entire datum before it supplies a DRK
solution.

## The response mechanism to investigate

The author's proposed mechanism is that a nonzero horizontal response E_K
balances the nonzero real phase response, preserving non-projective
reproduction. The current construction is provisional. We should investigate
the two responses together, rather than assume a scalar defect first and
then try to fit its correction into the datum.

| Clause | Joint role / proof obligation |
| --- | --- |
| C5 | Obtain the nonzero first-order real phase/absorber line from the realized action, together with the nonzero horizontal response required by the proposed balance. Nonzero K alone has not yet been proved to supply these response data. |
| C6 | Establish that the coupling and its primitive channel are generated by the same K, with no external choice, projection, weighting or counterterm. Joint generation prohibits external additions; the single-channel conclusion still needs proof. |
| C7 | Establish exhaustion of the intrinsically identified boundary response by its generated channel. Additional content in Σ′ need not lie in that channel. Boundary identification and the line conclusion must be proved, not inferred from a scalar balance equation or one produced state. |

Horizontal response and the real phase line have different types. “Balance”
therefore needs the coupling supplied by the action; it is not an equality
between a horizontal vector and a vertical vector. In particular, the
published notation E_boundary = L_R cannot silently identify a complex
horizontal space with a real vertical line. The existing conditional
dimension theorem exposes that missing response bridge explicitly.

The central calculation is the whole-state action and its first response,
with K, g_K and μ_K maintained throughout. From that calculation, establish
what fails in the datum if the generated response vanishes, if its handling
requires an external operation, or if a relevant boundary contribution remains
unabsorbed. A retained state variation outside a scalar orbit is not by itself
such a contribution. These are necessity arguments about the same
realization, not three freely chosen inputs.

Exact return of the final kernel can coexist with nonzero internal or
produced-state response. Differentiating the final constant K component alone
will not determine that response or its balance. Likewise, a phase rotation
available in a complex Hilbert representation does not by itself identify
the response used by the whole-state action.

## Effect on the current development

- C7 remains an explicit hypothesis of the checked dimension theorem until
  it is derived. Deriving it is now part of the same active C5–C7 problem,
  rather than a separate optional investigation.
- The scalar-defect/Riesz results remain valid conditional mathematics.
  They are one possible tool, not the definition of response or a necessary
  route to C5–C7.
- The existing positive-kernel and fixed-measure results remain applicable
  within their stated scopes. No full response necessity or CH² existence
  theorem is added by this clarification.

See [the construction audit](datum-construction-audit.md),
[the earlier conditional derivation](c4-c6-derivation.md), and
[the checked C7 dimension consequence](c7-selection.md).

## Lean implementation and new consequences

`JointResponse.Requirements.NecessityTarget` now states

\[
\forall R,\quad D(R)\to(C1\land C2\land C3\land C4)(R)
\to(C5\land C6\land C7)(R).
\]

The full datum remains available alongside C1–C4. The logical equivalence
with necessity of each clause, composition with already derived C1–C4, and
exclusion by failure of any clause are checked. These are specifications and
logical consequences; there is no inhabitant asserting the full DRK necessity
theorem. The predicates must eventually be instantiated by the same concrete
realization. Previously developed Lean theorems are available without a
requirement to prove the clauses independently.

The following mathematical steps are also checked:

| Result | Explicit scope / inputs |
| --- | --- |
| Nonzero K supplies a nonzero section k and a real phase line ℝ(ik), of real dimension one; the curve exp(it)k has derivative ik at zero | Positive complex representation, constructed as H_K from K. This supplies section-fiber phase, not yet the action's boundary response or a derivation of the complex field. |
| The phase line is equivariant under complex linear isometries; common unit phase preserves the Gram kernel | Line attached to a section. No global preferred section or boundary channel is asserted. |
| Exact Gram-kernel return by a continuous complex-linear T gives T* T = I and preserves the entire H_K inner product and norm | Uses density of kernel sections; no supplied isometry or replacement measure. T must still be identified with the relevant action/response. |
| A norm-preserving linear response cannot discard any admitted direction | The response norm is positive; identifying it with the maintained metric is an explicit bridge. |
| If that same response lands in the finite-dimensional generated absorber, the absorber exhausts the admitted response | C7 is the conclusion, not a hypothesis. Channel containment and finite dimension are explicit inputs; exact return of K alone has not been proved to supply them. A second theorem allows an arbitrary-dimensional channel if the response fixes it. |
| This exhaustion plus the existing complex-line and CR-count inputs yields n=2 | Reuses `Exhaustion.dimension_two`; the real-to-complex response bridge remains explicit. |
| Nonzero horizontal x gives positive real contact response ω(x,ix)=2‖x‖²; balancing a nonzero real phase through this pairing requires x≠0 | The already formalized complex Heisenberg candidate, in any horizontal dimension. |
| In the earlier scalar-defect route, preservation of the whole response norm by its canonical correction forces A=absorber(r) | Nonzero r, absorber(r)⊆A, and ‖correction(r(v))‖=‖v‖ for every v∈A. No additional C7 hypothesis. This correction must be the entire response for the norm premise to apply. |

The kernel-transport proof extends the returned Gram identity from evaluation
sections to all of H_K using their dense span. The finite-channel exhaustion
proof uses injectivity to bound the admitted dimension by the channel
dimension. Since the channel is already an admitted subspace, they must be
equal. The complex-line hypothesis provides the finite dimension needed in
the dimension-two corollary. No pointwise fixation of that line is required.
For an arbitrary-dimensional channel, an alternative proof uses fixation:
T(T(x))=T(x) and injectivity give x=T(x). Neither proof identifies a real
vertical line with a complex horizontal space.

The optional lemmas do not finish C5–C7 from the full datum. The remaining
source claim concerns the action's intrinsic boundary phase and horizontal
responses, with their K-derived metric and transport. It does not require all
produced-state response to land in one channel. The canonical scalar correction
supplies containment and fixation only in that optional route; its hypothesis
cannot be required of the full action without justification.

Lean files:
[PhaseResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean),
[KernelTransport.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean),
[JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean), and
[ScalarResponse.lean](../../Drk/Papers/NoFreeParameters/ScalarResponse.lean).
The [checks](../../checks/JointResponseChecks.lean) exercise a phase transport
that preserves K without fixing vectors, a projection that loses response
norm, and nonzero contact response in different horizontal dimensions. These
are scope tests, not claims of full DRK realizations.
