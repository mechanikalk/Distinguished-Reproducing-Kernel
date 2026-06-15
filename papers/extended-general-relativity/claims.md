# Claim And Dependency Table

Source imported into the project:

- Original TeX: `/Users/socrates/projects/physics/Extended_General_Relativity_v6.tex`
- Original PDF: `/Users/socrates/projects/physics/Extended_General_Relativity_v6.pdf`

Project source: `tex/main.tex`

Generated PDF target: `pdf/extended_general_relativity.pdf`

## Purpose

This paper treats Extended General Relativity as the covariant metric
representative of the radial row of the Distinguished Reproducing Kernel (DRK)
closure-response hierarchy.  It
does not extend GR by adding arbitrary fields to the metric side.  Instead, it
keeps the Einstein-form metric representative and replaces the single classical
stress-energy source by a covariant reading of radial closure response together
with radial self-response, transport-radial, configuration-radial, and
phase-radial cross terms.

## Review Status

Reviewed for FPL intake as a downstream metric-projection manuscript.  The main
formalization boundary is the representative map: the response hierarchy is the
exact object, while tensor and exterior-form equations are classical
representative readings.  Physical discussion of dark-matter-like response,
variable inertia, effective non-constant measured `G`, direct phase-radial
coupling, and null-boundary behavior should remain interpretive until the corresponding
projection maps and observables are specified.

## Main Claim Inventory

| Label | Claim | Status | Dependency |
| --- | --- | --- | --- |
| Representative discipline | Metric tensors, stress-energy representatives, and exterior source forms are representative readings of exact DRK response blocks, not exact DRK primitives. | Definition | Projection discipline / origin-energy-time-momentum-mass |
| Closure update import | The upstream object is `T_K(Sigma) = (K, Sigma')`, keeping maintained kernel data distinct from the closed response state. | Imported structure | DRK / FPL |
| Polar comparison sectors | `Theta` and `A = d vartheta` are radial/modulus and phase/connection projections of the same normalized overlap comparison. | Imported structure | Generalized forces |
| Response hierarchy | The sectoral directions `q,u,A,Theta` carry responses `R_a = D_a T_K`, `H_ab = D_b D_a T_K`, and `T_abc = D_c D_b D_a T_K`. | Imported structure | Generalized forces |
| Galaxy-scale radial self-response | `H_ThetaTheta` is imported as the response slot for induced metric-visible closure load developed in the dark-closure-load manuscript. | Imported interpretation | Dark closure load |
| Lowest radial metric representative | `R_Theta` has a covariant metric representative `S^(Theta)_{mu nu}`, with metric side represented by `G_{mu nu} + Lambda g_{mu nu}`. | Definition | Radial response sector / metric projection |
| GR as truncation | Ordinary GR is recovered when off-diagonal sectoral responses and radial self-susceptibility are suppressed, absorbed into the classical source, or projected below resolution. | Proposition | Lowest radial metric representative |
| Block-coupled response matrix | Linear response variations satisfy `delta R_a = sum_b H_ab delta x^b + O(delta x^2)`, and the radial row contains `H_Theta q`, `H_Theta u`, `H_Theta A`, and `H_ThetaTheta`. | Formal response anatomy | Response hierarchy |
| Radial closure source functional | The radial source through third order is `R_Theta + sum_a H_Theta a[delta x^a] + 1/2 sum_ab T_Theta ab[delta x^a,delta x^b] + ...`. | Definition | Response hierarchy |
| Cross-term metric representative | The covariant metric source is expanded into representatives of `Theta`, `ThetaTheta`, `qTheta`, `uTheta`, `ATheta`, and third-order mixed blocks. | Definition | Radial source functional |
| Projected conservation | The total covariant source representative must be divergence-free because the Einstein-form metric representative is divergence-free. | Constraint | Bianchi identity / representative map |
| Projected source consistency | Cross terms are constrained by projected conservation; individual channels may exchange source weight, but the total source must satisfy the divergence-free condition. | Proposition | Projected conservation |
| Radial self-response | `H_ThetaTheta` is the radial susceptibility slot and the anatomical location of dark-matter-like induced metric-visible load. | Interpretation / imported target | Dark closure load |
| Transport-radial response | `H_uTheta` / `H_Theta u` records compatibility between transport response and radial load, giving the natural slot for equivalence-principle and variable-inertia representatives. | Interpretation | Generalized forces / origin-energy-time-momentum-mass |
| Configuration-radial response | `H_qTheta` / `H_Theta q` records radial variation of configuration response and is closest to potential-gradient or tidal representative language. | Interpretation | Generalized forces |
| Phase-radial response | `H_ATheta` / `H_Theta A` is the direct mixed phase-radial response, upstream of electromagnetic stress-energy construction. | Interpretation | Generalized forces |
| Third-order mixed terms | `T_qATheta`, `T_uATheta`, and `T_AThetaTheta` represent geometry-conditioned, transported, and phase-modulated radial response variations. | Interpretation / target | Response hierarchy |
| Compact DRK-GR equation | `G[g] leadsto kappa_K Pi_cov(R_Theta + H_Theta a delta x^a + 1/2 T_Theta ab delta x^a delta x^b + ...)`. | Representative equation | Radial closure source functional |
| Final EGR tensor form | `G_{mu nu} + Lambda g_{mu nu} = kappa_K T^EGR_{mu nu}`, with `T^EGR` decomposed into covariant representatives of radial and mixed response blocks. | Representative equation | Compact DRK-GR equation |
| Exterior-form representative | The Einstein three-form equation is extended by replacing the ordinary source three-form with the covariant three-form representative of radial closure response. | Representative equation | Differential-form metric representative |
| Standard extended-gravity comparison | MOND/AQUAL, scalar-tensor, `f(R)`, Einstein-Cartan, Kaluza-Klein, and Mach-like theories are treated as possible classical representative slots, not as exact identifications. | Anatomical comparison | Cross-term source side |
| Source-side extension | The manuscript's central contrast is that standard extended gravity extends the metric equation, while DRK extends the source side read by the metric equation. | Summary claim | All prior rows |

## Review Flags

- The manuscript alternates between `H_uTheta` and radial-row notation
  `H_Theta u`.  Formalization should choose an index convention and require
  an explicit commutation/symmetry hypothesis before identifying them.
- The conservation statement is a projected constraint on the total
  representative source.  It should not be read as a proof that each response
  channel is separately conserved.
- The physical discussion is useful as a target map, but laboratory
  laboratory phase-radial effects, null-boundary behavior, and effective variation of
  measured `G` are not yet derived observables.

## Downstream Impact

This paper sits after the sectoral response calculus, origin of classical
primitives, dark closure load, gravitational structure, and Einstein spacetime
workspaces.  It supplies the source-side anatomy for any later metric,
weak-scalar, null-boundary, or mixed phase-radial projection theorem.
