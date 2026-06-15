# FPL Paper Inventory For The DRK Prose Exposition

Inventory date: 2026-05-21.

Working repo:

```text
/Users/socrates/projects/physics/fpl
```

Book workspace:

```text
books/drk-prose-exposition/
```

## Summary

The FPL repo currently contains 21 paper folders under `papers/`, with 22 PDF files total because
`no-free-parameters` has both a current unified PDF and a legacy/source PDF. Every paper folder has
`claims.md` and `lean.md`. Six paper folders have editable TeX sources in addition to PDFs:

- `no-free-parameters`
- `u2-stabilizer-selection`
- `hawking-boundary-sector-reduction`
- `finite-boundary-load-cosmological-rebranching`
- `manyverse-reorigin-covering`
- `inflation-s3-gate`

The rest are PDF-primary for now. For book work, review TeX when available, but review the PDF when
the PDF is newer, more complete, or the only source.

## Intake Priority For The Book

Immediate core:

1. `rkhs-vs-drk`
2. `no-free-parameters`
3. `scalar-obstruction-rigidity`
4. `boundary-scalar-obstruction-rigidity`
5. `global-bergman-rigidity`
6. `u2-stabilizer-selection`
7. `quantum-foundations`
8. `effective-non-unitary-dynamics`
9. `thermodynamics`
10. `hawking-boundary-sector-reduction`

High-value extensions:

1. `thermodynamics-across-scales`
2. `generalized-forces`
3. `dark-closure-load-second-order-theta-response`
4. `thermodynamic-closure-pressure-dark-energy`
5. `effective-field-representations`
6. `semiclassical-structure`
7. `einstein-spacetime`
8. `extended-general-relativity`
9. `vacuum-structure`

Cosmology block:

1. `finite-boundary-load-cosmological-rebranching`
2. `manyverse-reorigin-covering`
3. `inflation-s3-gate`

Appendix or later-specialist block:

1. `prime-equation`
2. `riemann-hypothesis`

## Paper Inventory

| Paper ID | Source State | Main Source | Role In The DRK Program | Book Use |
| --- | --- | --- | --- | --- |
| `rkhs-vs-drk` | PDF-primary; claims + Lean map | `papers/rkhs-vs-drk/pdf/RKHS_vs_DRK.pdf` | Expository contrast between ordinary RKHS theory and DRK exact self-reproduction. Clarifies why `T_K = K` is not merely RKHS evaluation language. | Early conceptual bridge before Chapter 1 or as a preface note. |
| `no-free-parameters` | TeX + two PDFs; claims + Lean map | `papers/no-free-parameters/tex/no-free-parameters.tex`; `pdf/no-free-parameters-unified.pdf`; `pdf/No_Free_Parameters-19.pdf` | Core FPL theorem ladder from exact non-projective closure to the canonical `CH^2` branch. | Central source for Parts I-II. Must be reviewed before drafting exact closure or geometry-selection chapters. |
| `scalar-obstruction-rigidity` | PDF-primary; claims + Lean map | `papers/scalar-obstruction-rigidity/pdf/Rigidity_of_Berman-1.pdf` | Perturbative rigidity note showing nonconstant unitary-invariant kernel perturbations create non-scalar obstruction. | Technical support for why the Bergman class is rigid; likely boxed/appendix material in Part I. |
| `boundary-scalar-obstruction-rigidity` | PDF-primary; claims + Lean map | `papers/boundary-scalar-obstruction-rigidity/pdf/Boundary_Scalar_Obstruction_Rigidity-1.pdf` | Boundary contact-volume and scalar-obstruction class-selection note. | Supports the boundary/contact normalization story and later `S^3` boundary language. |
| `global-bergman-rigidity` | PDF-primary; claims + Lean map | `papers/global-bergman-rigidity/pdf/Global_Bergman_Rigidity-1.pdf` | Programmatic bridge from boundary rigidity to global Bergman power-law form. | Use carefully as a bridge; distinguish completed results from programmatic uniqueness targets. |
| `u2-stabilizer-selection` | TeX + PDF; claims + Lean map | `papers/u2-stabilizer-selection/tex/main.tex`; `pdf/u2_stabilizer_selection.pdf` | Downstream local consequence of FPL-selected `CH^2`: primitive finite local reproduction has compact automorphism group `U(2)`. | Core Part II source for local evaluation, local shell/link structure, and `U(2)` explanation. |
| `quantum-foundations` | PDF-primary; claims + Lean map | `papers/quantum-foundations/pdf/Quantum_Foundations-6.pdf` | Derives Born-density, interference, and Schrodinger-form structures from normalized overlap and exact-normalized evolution. | Key source for explaining probability and quantum kinematics before measurement-specific reduction. |
| `effective-non-unitary-dynamics` | PDF-primary; claims + Lean map | `papers/effective-non-unitary-dynamics/pdf/Effective_Non_Unitary_Dynamics.pdf` | Root interaction-first account of irreversible sector reduction and effective non-unitarity before measurement. | Core Part III source for preserved quotients, non-faithfulness, and measurement firewall. |
| `thermodynamics` | PDF-primary; claims + Lean map | `papers/thermodynamics/pdf/Thermodynamics_Laws_as_Mathematical_Identities-9 (3).pdf` | Exact thermodynamic laws on forced `CH^2`: one-point contrast, canonical family, saturation, renormalized third-law statement. | Core Part IV source and style model for proof-first downstream physics. |
| `thermodynamics-across-scales` | PDF-primary; claims + Lean map | `papers/thermodynamics-across-scales/pdf/Thermodynamics_Across_Scales-1.pdf` | Shell-core crossover and local Gaussian emergence on exact-normalized `CH^2`. | Use after the basic thermodynamic chapter to explain scale regimes without adding coarse-graining prematurely. |
| `hawking-boundary-sector-reduction` | TeX + PDF; claims + Lean map | `papers/hawking-boundary-sector-reduction/tex/main.tex`; `pdf/main.pdf` | Boundary sector reduction, horizon-accessible quotients, and exterior thermal readout. | Core boundary/horizon/Hawking source for Part IV. |
| `generalized-forces` | PDF-primary; claims + Lean map | `papers/generalized-forces/pdf/sectoral_response_calculus_for_exact_closure.pdf` | *A Sectoral Response Calculus for Exact Closure*: sector-resolved response calculus for local configuration, transport, radial/modulus, and phase/connection directions. | Mid-book bridge from exact closure to ordinary force language. Likely needs careful prose simplification. |
| `origin-energy-time-momentum-mass` | TeX + PDF; claims + Lean map | `papers/origin-energy-time-momentum-mass/tex/main.tex`; `pdf/origin_energy_time_momentum_mass.pdf` | *The Origin of Energy, Time, Momentum, and Mass*: energy, time, momentum, and mass as representatives of closure contrast, entropy-oriented progression, phase-clock calibration, `R_u`, and `H_uu`. | Bridge from exact closure/response calculus into classical primitive language; useful before dark-sector and gravity chapters. |
| `dark-closure-load-second-order-theta-response` | TeX + PDF; claims + Lean map | `papers/dark-closure-load-second-order-theta-response/tex/main.tex`; `pdf/dark_closure_load_second_order_theta_response.pdf` | *Dark Matter Without Particles: Galaxy-Scale Phenomenology from Second-Order Radial Susceptibility*: galaxy-scale dark-sector phenomenology as the metric projection of the second radial response `H_ThetaTheta`, with induced dark closure load and baryonic Tully-Fisher scaling. | Specialist bridge from sectoral response calculus to dark-sector phenomenology. Use after gravity/spacetime foundations are introduced. |
| `thermodynamic-closure-pressure-dark-energy` | TeX + PDF; claims + Lean map | `papers/thermodynamic-closure-pressure-dark-energy/tex/main.tex`; `pdf/thermodynamic_closure_pressure_dark_energy.pdf` | *Dark Energy as Thermodynamic Closure Pressure: Deriving the Cosmological Constant from Exact Closure*: branch-scale pressure from exact closure, with inverse-area dark-energy density and cosmological-constant representative. | Specialist bridge from thermodynamics to cosmological dark energy. Pairs naturally with the dark-closure load paper. |
| `extended-general-relativity` | TeX + PDF; claims + Lean map + review | `papers/extended-general-relativity/tex/main.tex`; `pdf/extended_general_relativity.pdf` | *Extended General Relativity*: source-side extension of the Einstein metric representative by retaining the radial closure-response row, radial susceptibility, and mixed sectoral cross terms. | Use after generalized forces, origin primitives, gravitational structure, Einstein spacetime, and dark closure load; keep physical/device interpretations explicitly downstream of projection maps. |
| `effective-field-representations` | PDF-primary; claims + Lean map | `papers/effective-field-representations/pdf/Effective_Field_Representations-2.pdf` | Treats continuum field, gauge, superspace, and minisuperspace descriptions as representations of the closure-selected branch. | Important firewall source: fields are downstream representations, not primitive ambient ontology. |
| `semiclassical-structure` | PDF-primary; claims + Lean map | `papers/semiclassical-structure/pdf/Semiclassical_Structure_of_the_Distinguished_Reproducing_Kernal-1.pdf` | WKB/semi-classical phase-amplitude system, Hamilton-Jacobi sector, and exact-normalized quantum correction. | Bridge chapter source between quantum kinematics and spacetime reconstruction. |
| `einstein-spacetime` | PDF-primary; claims + Lean map | `papers/einstein-spacetime/pdf/Einstein_Spacetime.pdf` | Spacetime reconstruction from closure-compatible Einstein-value metric sector and Hamilton-Jacobi constraints. | Needed for any prose chapter connecting DRK to relativistic spacetime. |
| `vacuum-structure` | PDF-primary; claims + Lean map | `papers/vacuum-structure/pdf/Vacuum_Structure.pdf` | Source-free Einstein-sector specialization, zero-vacuum baseline, residual vacuum potential, and cosmological-constant interpretation. | Use in later spacetime/cosmology chapters; keep physical interpretation downstream. |
| `finite-boundary-load-cosmological-rebranching` | TeX + PDF; claims + Lean map | `papers/finite-boundary-load-cosmological-rebranching/tex/main.tex`; `pdf/finite_boundary_load_and_cosmological_rebranching.pdf` | Heat-death closure obstruction, finite `S^3` boundary/contact load, radius selection, and metric-branch release. | First source for Part V cosmological reorigin. |
| `manyverse-reorigin-covering` | TeX + PDF; claims + Lean map | `papers/manyverse-reorigin-covering/tex/main.tex`; `pdf/manyverse_from_drk.pdf` | Persistent reorigin nodes, finite-multiplicity radiation/contact covering, and CMB-imprint conjecture. | Second source for Part V; use as global recurrence/covers chapter. |
| `inflation-s3-gate` | TeX + PDF; claims + Lean map | `papers/inflation-s3-gate/tex/main.tex`; `pdf/inflation_from_drk.pdf` | Inflation as an `S^3`-only pre-radiative gate; radiation-exclusion reorigin; clean branch isolation. | Third source for Part V; use as gate/isolation/inflation chapter. |
| `prime-equation` | PDF-primary; claims + Lean map | `papers/prime-equation/pdf/The_Prime_Equation.pdf` | Gaussian-rational locus, arithmetic node data, Euler factors, and Dedekind zeta branch. | Later appendix or separate arithmetic exposition. Do not let it distract the physics prose spine. |
| `riemann-hypothesis` | PDF-primary; claims + Lean map | `papers/riemann-hypothesis/pdf/The_Riemann_Hypothesis-2.pdf` | Theta self-duality and critical-line claims for the Gaussian branch. | Later appendix or separate arithmetic sequel. Needs extra caution around claim status. |

## Papers Present In The Smaller Workspace But Not Yet As FPL Paper Folders

The earlier planning workspace included these extension outlines:

- measurement and observers;
- Bell/coupled experiments;
- quantum computing limits.

In FPL, related material appears under `quantum-foundations` and
`effective-non-unitary-dynamics`, but the exact paper folders above are not currently present as
separate FPL `papers/<id>/` workspaces. If these remain part of the prose book, either migrate them
into FPL paper folders or treat them as external source notes until they are FPL-owned.

## Recommended Review Order Before Drafting

For the first prose chapters, review in this order:

1. `rkhs-vs-drk`
2. `no-free-parameters`
3. `scalar-obstruction-rigidity`
4. `boundary-scalar-obstruction-rigidity`
5. `global-bergman-rigidity`
6. `u2-stabilizer-selection`
7. `quantum-foundations`
8. `effective-non-unitary-dynamics`

This keeps the exposition anchored in exact reproduction and geometry selection before it explains
downstream physics.

For the first physics-extension chapters, review:

1. `thermodynamics`
2. `thermodynamics-across-scales`
3. `hawking-boundary-sector-reduction`
4. `finite-boundary-load-cosmological-rebranching`
5. `manyverse-reorigin-covering`
6. `inflation-s3-gate`

## Source Handling Notes

- `docs/reference-set.md` is the repo-level manifest for PDF references and formalization order.
- `papers/README.md` defines paper workspace conventions.
- Use `claims.md` for theorem inventory and `lean.md` for formalization ownership.
- Review PDFs directly for PDF-primary papers. Do not infer content from folder names alone.
- Treat physical correspondences, postulates, and conjectures as downstream prose material, not as
proved mathematical facts.
