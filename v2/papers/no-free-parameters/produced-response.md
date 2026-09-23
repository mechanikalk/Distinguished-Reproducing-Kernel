# Response retained in the produced state

September 21, 2026. This corrects the attempted C5–C7 derivation after the
author distinguished surviving content in Σ′ from a change to K. Whole-state
cyclicity, containment of all state increments in a scalar channel, and
future failure of every off-channel state variation are **not DRK requirements**.
They have been removed from the active list of necessities. The existing
conditional lemmas remain valid as optional sufficient tools.

## What is now proved from reproduction

Implementation:
[ProducedResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean).

For the actual action P and admitted domain D, define its response set by
differentiating its actual output along differentiable curves in D. Both
the pair response and the produced-state response are computed this way.
No response subspace, projection, channel or rank is supplied.

Lean proves the exact equality

\[
\mathcal R_{\mathrm{pair}}(s)
=\{(0,w):w\in\mathcal R_{\Sigma'}(s)\}.
\]

This retains every realized state response and leaves zero variation in the
kernel component. It is stronger than checking one selected direction. It
does not identify the response with a line. Nor is it a definition of C7.

Renewed admission gives

\[
w\in\mathcal R_{\Sigma'}(s)
\Longrightarrow w\text{ is an admitted variation at }R_K(s).
\]

For a differentiable realized state update, let s_n=R_K^n(s), and let J_n
be the derivative of that same iterated update. Along each admitted curve
γ through s with velocity v, Lean proves at every n

\[
\frac{d}{dt}\bigg|_{0}T_K(R_K^n(\gamma(t)))=(0,J_{n+1}v),
\]

and J_{n+1}v is an admitted next-input variation at s_{n+1}. Thus the retained
response participates in the recursive relation; it is not discarded between
returns. No ambient-open admission, metric bound, scalar cyclicity, line
rank, or future-detection hypothesis is used. Differentiability is explicit
where a derivative is calculated, not inserted as a new selection clause.

## Source correspondence and the still unproved line claim

DRK §§2–4 explicitly places response, residue and other content in Σ′ and
requires exact K return plus renewed admission. Published FPL's “Boundary
Response” likewise says that non-kernel contributions must be absorbed as
produced-state content. The theorem above establishes this component-level
statement for realized first responses and their recursion.

The geometric boundary response V_K/E_K is a further identification, not the
entire set of derivatives of Σ′. The proof above therefore does not discard
anchor motion, radial content, phase content or other retained state data,
and does not call their survival a C7 obstruction.

The published “Primitive Absorber Line” and “No External Multiplicity” arguments
make the further passage from one produced state to one primitive response
channel. That passage is not supplied by pair-valued response absorption:
one state can retain several independent components. The later working
manuscript distinguishes the vertical real line from the horizontal response
and states the quadratic/exhaustion test separately. Its pointed-level and
paired-section calculations also explicitly distinguish boundary fibers from
the rest of the produced response.

No theorem deriving that single boundary channel from the full datum has
been obtained here. In particular, the equality above must not be relabeled
“C7 proved,” and an arbitrary selected slice of Σ′ must not be named the
complete boundary response. The remaining task is the source claim's actual
intrinsic boundary identification and line proof, using the same construction.
This is an unproved conclusion, not permission to impose a new condition on
all of Σ′. Neither a different whole-state update nor elimination of the
surviving state direction is required by this calculation.

Source locations, preserved without modification:

- [DRK, §§2–4](../distinguished-reproducing-kernel/tex/main.tex).
- [Published FPL, Integral Closure and the First-Order Absorber](tex/no-free-parameters-hybrid.tex).
- [Working FPL, simultaneous closure test](../../../papers/no-free-parameters/tex/no-free-parameters-hybrid.tex).
- [Working paired-section response](../../../papers/no-free-parameters/tex/paired-section-response.tex).

## Verification

[ProducedResponseChecks.lean](../../checks/ProducedResponseChecks.lean) tests
the surviving complex direction through every recursive return, exact
response-set membership and renewed admission. A second test uses a domain
contained in a line inside a plane: the ambient returned-kernel derivative
need not vanish transverse to admission, while every realized admitted pair
response has zero kernel component. It also rejects nonzero kernel drift as
an element of the realized pair-response set. Six theorem dependencies are
audited; no custom axiom or proof placeholder is added.
