# Manuscript Review

## Overall Assessment

`Extended General Relativity` is a good downstream FPL paper to add as a
metric-projection and source-side workspace.  Its strongest contribution is
the discipline that the Einstein-form equation is retained only as a covariant
representative, while the right-hand side is expanded from the exact radial
closure-response hierarchy.  That keeps the paper tied to `Generalized Forces`,
`Origin Energy Time Momentum Mass`, `Dark Closure Load`, `Gravitational
Structure`, and `Einstein Spacetime` rather than making it a phenomenological
GR modification.

## Strengths

- The manuscript clearly separates exact DRK response objects from classical
  tensor representatives.
- The core EGR source equation is structurally useful: it gives a single place
  to collect `R_Theta`, `H_ThetaTheta`, mixed radial blocks, and third-order
  variations.
- The projected conservation constraint correctly places a burden on the total
  representative source instead of treating cross terms as arbitrary add-ons.
- The comparison to standard extended-gravity theories is framed anatomically,
  which is the right level of strength for the current formal state.

## Revision And Formalization Risks

1. Index orientation needs to be made uniform before Lean intake.  The prose
   naturally discusses `H_uTheta`, while the radial-row expansion uses
   `H_Theta u`.  A commutation hypothesis can bridge them, but it should not be
   implicit.
2. `Pi_cov` carries most of the mathematical burden.  The project should define
   its domain, codomain, compatibility conditions, and conservation interface
   before proving any EGR theorem.
3. The conservation condition is total-source conservation.  Individual channel
   conservation should not be inferred unless a channel-level theorem is added.
4. The interpretive sections on effective measured `G`, direct phase-radial
   coupling, null boundaries, and closure fronts are valuable target notes, but
   they should remain marked as representative interpretations until observables
   are derived.

## Publication Pass 1

The first publication pass simplified the opening DRK language, expanded
`Distinguished Reproducing Kernel (DRK)` on first use, added a contribution and
scope subsection, and softened the physical target sections so they read as
representative slots rather than derived effects.  The next pass should tighten
the assumptions behind `Pi_cov`, choose a consistent index convention for
`H_uTheta` versus `H_Theta u`, and decide how much of the interpretive section
belongs in the main paper.

## Integration Decision

Add as `papers/extended-general-relativity/` with PDF, TeX source, claim table,
Lean map, and this review.  Treat it as an active downstream working paper in
the closure-response / metric-projection branch.
