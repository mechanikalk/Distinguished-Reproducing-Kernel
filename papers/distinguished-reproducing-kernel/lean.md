# Lean Map: Distinguished Reproducing Kernel

Canonical module:

- `Drk.Papers.DistinguishedReproducingKernel`

Current declarations include:

- `Substate`
- `StrictSubstate`
- `DRKEquation`
- `DRKEquation.scalar_eq_one`
- `DRKEquation.scalarBasis_eq_basis`
- `DRKEquation.closure_value_constraint`
- `DRKEquation.closure_constraint`
- `DRKEquation.admissibility_constraint`
- `DRKEquation.admissibility_follows_from_datum`
- `DRKEquation.reproduction_nonprojective_follows_from_datum`
- `DRKEquation.closure_pair_constraint`

Near-term intake targets:

- Add explicit `Adm_K` and `Rep_K` event interfaces mirroring the updated manuscript.
- Separate algebraic DRK closure facts from analytic realization obligations.
- Add theorem interfaces for stable, presentation-independent closure values.
- Map normalized-overlap and metric-identity claims to upstream complex/Kahler geometry modules.
- Preserve the distinction between exact reproduced basis and forbidden scalar/basis drift.
