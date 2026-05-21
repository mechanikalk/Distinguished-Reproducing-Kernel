# Physics Paper Reference Set

This manifest tracks the local paper corpus as FPL-owned working extensions.
Every active PDF reference now lives under `papers/<paper-id>/pdf/`; paper-local
`claims.md` and `lean.md` files are the intake surface for turning each paper
into Lean declarations.

## Scope

Inventory command:

```sh
rg --files papers -g '*.pdf'
```

Current count: 22 PDFs.

## Formalization Queue

1. Core exact-closure spine.
2. Bergman/scalar-obstruction rigidity.
3. Downstream exact `CH^2` mathematical physics.
4. Closure-response calculus and field representations.
5. Interaction, quantum-foundation, and arithmetic branches.
6. Cosmological and reorigin extensions.

This order keeps later papers from importing informal consequences before the
upstream exact-closure and geometry-selection packages have stable names.

Expository references are kept outside the theorem queue unless a later intake
pass finds a specific formal claim.

## Core Exact-Closure Spine

| ID | Source | Pages | Role | First Lean target |
| --- | --- | ---: | --- | --- |
| `fpl-unified` | [`../papers/no-free-parameters/pdf/no-free-parameters-unified.pdf`](../papers/no-free-parameters/pdf/no-free-parameters-unified.pdf) | 20 | Current unified FPL manuscript and canonical statement spine. | `Drk.Papers.NoFreeParameters` |
| `fpl-legacy` | [`../papers/no-free-parameters/pdf/No_Free_Parameters-19.pdf`](../papers/no-free-parameters/pdf/No_Free_Parameters-19.pdf) | 17 | Earlier fixed-point-law manuscript, retained as a claim-label and regression cross-check. | `Drk.Papers.NoFreeParameters` |

## Expository Reference Notes

| ID | Source | Pages | Role | Formalization status |
| --- | --- | ---: | --- | --- |
| `rkhs-vs-drk` | [`../papers/rkhs-vs-drk/pdf/RKHS_vs_DRK.pdf`](../papers/rkhs-vs-drk/pdf/RKHS_vs_DRK.pdf) | 6 | Explanatory prose comparing standard RKHS evaluation with the DRK organizing principle. | Reference-only; no downstream theorem target planned. |

## Bergman And Scalar-Obstruction Rigidity

| ID | Source | Pages | Role | First Lean target |
| --- | --- | ---: | --- | --- |
| `scalar-obstruction-rigidity` | [`../papers/scalar-obstruction-rigidity/pdf/Rigidity_of_Berman-1.pdf`](../papers/scalar-obstruction-rigidity/pdf/Rigidity_of_Berman-1.pdf) | 7 | Perturbative rigidity note for unitary-invariant holomorphic perturbations of the Bergman kernel. | `Drk.Papers.ScalarObstructionRigidity` |
| `boundary-scalar-obstruction-rigidity` | [`../papers/boundary-scalar-obstruction-rigidity/pdf/Boundary_Scalar_Obstruction_Rigidity-1.pdf`](../papers/boundary-scalar-obstruction-rigidity/pdf/Boundary_Scalar_Obstruction_Rigidity-1.pdf) | 4 | Boundary contact-volume and scalar-obstruction class-selection note. | `Drk.Papers.BoundaryScalarObstruction` |
| `global-bergman-rigidity` | [`../papers/global-bergman-rigidity/pdf/Global_Bergman_Rigidity-1.pdf`](../papers/global-bergman-rigidity/pdf/Global_Bergman_Rigidity-1.pdf) | 3 | Programmatic global Bergman-rigidity bridge from boundary rigidity to global power-law form. | `Drk.Papers.GlobalBergmanRigidity` |

## Downstream Exact CH2 Mathematical Physics

| ID | Source | Pages | Role | First Lean target |
| --- | --- | ---: | --- | --- |
| `u2-stabilizer-selection` | [`../papers/u2-stabilizer-selection/pdf/u2_stabilizer_selection.pdf`](../papers/u2-stabilizer-selection/pdf/u2_stabilizer_selection.pdf) | 9 | Immediate stabilizer consequence of the FPL-selected `CH^2` branch: primitive finite local reproduction has full compact automorphism group `U(2)`, with boundary and sectoral structures treated as residues or partial reproductions. | `Drk.Papers.U2StabilizerSelection` |
| `thermodynamics` | [`../papers/thermodynamics/pdf/Thermodynamics_Laws_as_Mathematical_Identities-9 (3).pdf`](<../papers/thermodynamics/pdf/Thermodynamics_Laws_as_Mathematical_Identities-9 (3).pdf>) | 17 | Exact thermodynamic identities, exact-normalized measure, saturation, and third-law normalization. | `Drk.Papers.Thermodynamics` |
| `thermodynamics-across-scales` | [`../papers/thermodynamics-across-scales/pdf/Thermodynamics_Across_Scales-1.pdf`](../papers/thermodynamics-across-scales/pdf/Thermodynamics_Across_Scales-1.pdf) | 7 | Shell-core crossover and local Gaussian emergence for the exact `CH^2` canonical family. | `Drk.Papers.Thermodynamics.AcrossScales` |
| `quantum-foundations` | [`../papers/quantum-foundations/pdf/Quantum_Foundations-6.pdf`](../papers/quantum-foundations/pdf/Quantum_Foundations-6.pdf) | 15 | Born-density, interference, and Schrodinger-form consequences of normalized overlap and exact-normalized evolution. | `Drk.Papers.QuantumFoundations` |
| `semiclassical-structure` | [`../papers/semiclassical-structure/pdf/Semiclassical_Structure_of_the_Distinguished_Reproducing_Kernal-1.pdf`](../papers/semiclassical-structure/pdf/Semiclassical_Structure_of_the_Distinguished_Reproducing_Kernal-1.pdf) | 12 | WKB/semi-classical phase-amplitude system, Hamilton-Jacobi sector, and exact-normalized quantum correction. | `Drk.Papers.Semiclassical` |
| `einstein-spacetime` | [`../papers/einstein-spacetime/pdf/Einstein_Spacetime.pdf`](../papers/einstein-spacetime/pdf/Einstein_Spacetime.pdf) | 14 | Spacetime reconstruction from the closure-compatible Einstein-value metric sector and Hamilton-Jacobi constraints. | `Drk.Papers.EinsteinSpacetime` |
| `vacuum-structure` | [`../papers/vacuum-structure/pdf/Vacuum_Structure.pdf`](../papers/vacuum-structure/pdf/Vacuum_Structure.pdf) | 17 | Source-free Einstein-sector specialization, zero-vacuum baseline, and cosmological-constant interpretation. | `Drk.Papers.VacuumStructure` |
| `hawking-boundary-sector-reduction` | [`../papers/hawking-boundary-sector-reduction/pdf/main.pdf`](../papers/hawking-boundary-sector-reduction/pdf/main.pdf) | 6 | Boundary sector reduction and exterior thermal readout for Hawking radiation. | Paper workspace already has `claims.md` and `lean.md`. |
| `u2-stabilizer-selection` | [`../papers/u2-stabilizer-selection/pdf/u2_stabilizer_selection.pdf`](../papers/u2-stabilizer-selection/pdf/u2_stabilizer_selection.pdf) | 9 | Forced compact local stabilizer `U(2)` downstream of exact `CH^2` selection. | Paper workspace already has `claims.md` and `lean.md`. |

## Closure-Response And Field Representation Branches

| ID | Source | Pages | Role | First Lean target |
| --- | --- | ---: | --- | --- |
| `generalized-forces` | [`../papers/generalized-forces/pdf/Generalized_Forces_from_Exact_Closure.pdf`](../papers/generalized-forces/pdf/Generalized_Forces_from_Exact_Closure.pdf) | 23 | Sector-resolved response calculus for `q`, `u`, `A`, and `Theta`, including first, second, and third derivatives of exact closure. | `Drk.Papers.GeneralizedForces` |
| `effective-field-representations` | [`../papers/effective-field-representations/pdf/Effective_Field_Representations-2.pdf`](../papers/effective-field-representations/pdf/Effective_Field_Representations-2.pdf) | 13 | Coordinate, gauge, field, superspace, and minisuperspace languages as downstream representations of the closure-selected branch. | `Drk.Papers.EffectiveFieldRepresentations` |

## Interaction, Quantum-Foundation, And Arithmetic Branches

| ID | Source | Pages | Role | First Lean target |
| --- | --- | ---: | --- | --- |
| `effective-non-unitary-dynamics` | [`../papers/effective-non-unitary-dynamics/pdf/Effective_Non_Unitary_Dynamics.pdf`](../papers/effective-non-unitary-dynamics/pdf/Effective_Non_Unitary_Dynamics.pdf) | 22 | Interaction-induced irreversible sector reduction and effective non-unitarity before measurement-specific structure. | `Drk.Papers.EffectiveNonUnitaryDynamics` |
| `prime-equation` | [`../papers/prime-equation/pdf/The_Prime_Equation.pdf`](../papers/prime-equation/pdf/The_Prime_Equation.pdf) | 16 | Gaussian-rational locus, intrinsic node data, Euler factors, and the Dedekind zeta branch. | `Drk.Papers.PrimeEquation` |
| `riemann-hypothesis` | [`../papers/riemann-hypothesis/pdf/The_Riemann_Hypothesis-2.pdf`](../papers/riemann-hypothesis/pdf/The_Riemann_Hypothesis-2.pdf) | 11 | Theta self-duality and critical-line claims for the Gaussian branch. | `Drk.Papers.RiemannHypothesis` |

## Cosmological And Reorigin Extensions

| ID | Source | Pages | Role | First Lean target |
| --- | --- | ---: | --- | --- |
| `finite-boundary-load-cosmological-rebranching` | [`../papers/finite-boundary-load-cosmological-rebranching/pdf/finite_boundary_load_and_cosmological_rebranching.pdf`](../papers/finite-boundary-load-cosmological-rebranching/pdf/finite_boundary_load_and_cosmological_rebranching.pdf) | 10 | Finite boundary load, heat-death obstruction, and metric-branch release from saturated `S^3` closure load. | `Drk.Papers.FiniteBoundaryLoadCosmologicalRebranching` |
| `inflation-s3-gate` | [`../papers/inflation-s3-gate/pdf/inflation_from_drk.pdf`](../papers/inflation-s3-gate/pdf/inflation_from_drk.pdf) | 6 | Inflation as an `S^3`-only gate with radiation-exclusion reorigin. | `Drk.Papers.InflationS3Gate` |
| `manyverse-reorigin-covering` | [`../papers/manyverse-reorigin-covering/pdf/manyverse_from_drk.pdf`](../papers/manyverse-reorigin-covering/pdf/manyverse_from_drk.pdf) | 9 | Manyverse-level reorigin covering and CMB-imprint conjectural structure. | `Drk.Papers.ManyverseReoriginCovering` |

## Per-Paper Intake Checklist

For each reference, do the following before writing substantial Lean:

1. Create or update a paper workspace under `papers/<paper-id>/`.
2. Extract the theorem/proposition/definition inventory into `claims.md`.
3. Classify each claim as definitional, algebraic, analytic, geometric,
   asymptotic, normalization-specific, physical-interpretation, or speculative.
4. Add a `lean.md` map from claims to proposed declarations and owning modules.
5. Promote only stable shared prerequisites into `Drk.Papers.Common` or
   `Drk.Upstream`.
6. Encode interpretive physics claims as theorem interfaces or structured
   packages before adding downstream dependencies.
7. Run the Lean build and the no-hole/claim-target audits before treating a
   paper as formally integrated.

## Notes

- Loose top-level PDFs in `~/projects/physics` have been moved into
  `~/projects/physics/fpl/papers/` so the FPL proof project owns the working
  extension copies.
- The filename `Rigidity_of_Berman-1.pdf` appears to refer to Bergman rigidity.
  Keep the original filename in paths, but use `scalar-obstruction-rigidity` as
  the paper ID unless the source filename is corrected later.
