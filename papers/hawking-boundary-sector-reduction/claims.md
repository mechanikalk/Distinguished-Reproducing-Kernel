# Hawking Boundary Sector Reduction Claims

Source TeX: `tex/main.tex`  
Review PDF: `pdf/main.pdf`

Paper: Karl J. Kreder III, "Boundary Sector Reduction and Hawking Radiation: A DRK Account of Exterior Thermal Readout", working paper.

## Role In The FPL Graph

This working paper records a downstream physics application of the Fixed Point Law and DRK exact-closure program. FPL supplies the exact non-projective closure law, normalized overlap, exact-normalized identity, and closure-compatible `CH^2` branch. The Hawking paper uses those inputs to formulate boundary collapse, boundary-preserved quotients, and physical correspondence statements for horizon/radiation language.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| HBR.2 | Imported exact closure data | Imports exact closure, normalized overlap, contrast, and diagonal identity | `ExactClosureData`, `NormalizedOverlap`, `Contrast`, `ExactNormalizedIdentity` | FPL fixed-point law and exact branch selection |
| HBR.3 | Boundary collapse determines the collapse radius | Solves the formal `CH^2 -> S^3` boundary condition `rho_M(r_partial)=1` | `boundaryCollapseRadius_eq` | Closure-compatible `CH^2` radial model |
| HBR.4 | Boundary data as quotient pushforward | Defines boundary-preserved density by quotient pushforward | `BoundaryPreservedQuotient`, `boundaryPushforward` | Preserved-information quotient machinery |
| HBR.5 | Criterion for non-faithfulness | Distinct full densities with equal boundary pushforward imply non-faithfulness | `BoundaryQuotient.NonFaithful` | Non-unitary quotient reduction paper |
| HBR.5b | Non-faithfulness gives reduced non-invertibility | Reduced boundary data cannot invert to the full density when quotient is non-faithful | `boundaryReduction_noninvertible` | Effective non-unitary dynamics |
| HBR.6 | Boundary sector weights | Defines sector weights on the boundary quotient | `BoundarySectorFamily`, `BoundarySectorWeight` | Preserved sector data |
| HBR.6b | Boundary exponential family normalization | Formal exponential sector law normalizes when the partition function is finite | `BoundaryExponentialFamily.normalized` | Exact-normalized measure / thermodynamics analogy |
| HBR.7 | Boundary compression as refinement | Boundary-compressed signatures refine raw boundary-preserved signatures | `BoundaryCompression.Refinement` | Boundary compression and refinement machinery |
| HBR.8 | Correspondence corollaries | Physical radius, horizon, radiation, thermal form, and information-loss language are downstream correspondences | `HawkingCorrespondence` namespace | All prior formal claims |

## Open Formalization Problems

- Derive the compactness coordinate `rho_M(r)^2 = 2GM/(c^2 r)` directly from exact closure.
- Construct a controlled geometry-field witness proving boundary quotient non-faithfulness.
- Identify the exact hypotheses forcing the boundary sector law into the canonical exponential form.
- Compare the boundary quotient formulation with Page-curve and island-style descriptions.

