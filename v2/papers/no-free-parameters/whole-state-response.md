# Computing the response from the whole-state action

September 20, 2026. This continues the [joint C5–C7 investigation](joint-response-requirements.md)
using C1–C4 and the existing Lean results. The action-to-response bridge is
now checked for a specified differentiable realization. The intrinsic
single-channel conclusion is still open.

**September 21 correction:** the [produced-response theorem](produced-response.md)
now proves the complete pair/state response correspondence and renewed
admission along the recursive history, without a chosen tangent subspace or
an open admitted domain. The optional channel-containment lemmas below are
not requirements on the full state response. State directions retained in Σ′
need not lie in one scalar orbit.

The [stationary-return follow-up](return-stationarity.md) makes the zero kernel
derivative and its coupled balance explicit, including a scalar gradient
statement and a connected-chart converse with an exact return anchor.

## The response is computed, not supplied

In a real normed state chart, let f_P(s) be the produced-state component of
the actual partial action P.action. Define

\[
R_s=Df_P(s),\qquad E_{\mathrm{out},s}=R_s(A_s),
\]

where A_s is a specified candidate tangent subspace; its identification with
admitted variations must be justified by the realization. Lean obtains f_P
directly from P.action. Its arbitrary totalization outside the technical
domain does not affect the derivative when a local realized formula is
available. Differentiability is required to interpret R_s as a response.
No response map or response rank is a field of this construction.

The checked links to earlier results are:

- A reproductive transition gives the calculated produced state. On an open
  reproductive chart the derivative of the actual pair-valued output is
  (0,R_s): exact K return has zero first variation, while the whole produced
  state retains its own response.
- The C4 presentation/action correspondence identifies any locally stable
  limit formula with f_P and hence its derivative. Differentiability of that
  formula remains necessary; no interchange of derivatives and limits is used.
- Local realized formulas for the same partial action give the same derivative.

For a concrete **joint Gram action**, both outputs use the same continuous
complex-linear transport T:

\[
P.action(s)=(K_T,Ts),\qquad
K_T(z,w)=\langle Tk_z,Tk_w\rangle_K.
\]

The maintained kernel is identified with the RKHS kernel. An actual
reproductive transition then forces K_T=K by equality of the returned pair.
The earlier kernel-transport theorem gives preservation of the H_K norm.
The new derivative calculation gives R_s=T restricted to real scalars. Thus
norm preservation is proved for the response of **this same action**, without
another supplied response identification or Gram-return assumption. At a
nonzero section-state s, its phase tangent is retained: R_s(is)≠0.

This is a theorem about the displayed action formula. C3 must still justify
that formula, the state interpretation, and admitted variations for a DRK
realization. A positive complex representation, a technical derivative, an
admitted phase curve, and the geometric boundary response remain distinct
objects until the construction relates them.

## What remains of channel containment

For a real chart, Lean also proves that local preservation of distances from
s makes R_s norm-preserving and injective. This metric hypothesis concerns
the actual nonlinear update. It is a sufficient metric realization; equality
of metric tensors written at different points is not silently substituted for
this transport condition. For finite-dimensional A_s,

\[
\dim_{\mathbb R}R_s(A_s)=\dim_{\mathbb R}A_s.
\]

Calling the image “generated response” therefore does not give it rank one.
One optional sufficient condition can be stated directly on the action.
For a proposed finite-dimensional channel L_s, the condition is

\[
f_P(s+t v)-f_P(s)\in L_s
\quad(v\in A_s,\ t\text{ sufficiently near }0).
\]

Lean proves that this entails R_s(A_s)⊆L_s, by taking limits of difference
quotients in the closed subspace L_s. If L_s⊆A_s and the metric is preserved,
it then proves A_s=L_s. The first condition is a state-level sufficient route
to containment, not a newly asserted DRK axiom or a claim that every possible
channel proof must use affine increments.

**Still unproved:** identify the geometric boundary response of the intended
action and establish the claimed primitive line/exhaustion result for it.
Neither the whole real derivative nor all state increments are required to
lie in that line. No such boundary identification is asserted by these lemmas.

## A concrete limitation of the section-projection route

The parent project's working [section-state candidate](../../../papers/no-free-parameters/tex/section-state-candidate.tex)
was inspected read-only; it is not an imported v2 source. Its admitted
coefficient states are fixed by an idempotent reproducing projection. Lean
now proves the underlying implication using C1's predecessor condition:
every admitted state is fixed **when the content update is additionally
idempotent**. Neither idempotence nor state equality follows from exact K
return. No requirement of state inequality is added either. Where the
admitted chart is open, its response is the full identity.

Thus that admission argument retains all variations of its admitted chart.
It does not by itself select a one-channel chart. The parent draft likewise
leaves its whole-state and complete-response identification under test. This
is a limitation of that route, not a counterexample to the full DRK datum or
a proof that C5–C7 cannot follow from a stronger joint-generation argument.

Implementation: [WholeStateResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean).
The [checks](../../checks/WholeStateResponseChecks.lean) exercise a nonlinear
update, a partial technical domain, a nontrivial metric-preserving update,
the pair-valued derivative, and admitted idempotent histories. These chart
tests do not claim C3 or full DRK realization.
