# Companion Papers

These companion paper workspaces sit alongside the Fixed Point Law paper under
`../papers/`.  They should be used when expanding the formal claim table,
especially for scalar obstruction, Bergman rigidity, and global identification
steps.

For the full FPL-owned paper corpus, including downstream physics, arithmetic,
and cosmology extension workspaces, see [reference-set.md](reference-set.md).

## Sources

- `../papers/boundary-scalar-obstruction-rigidity/pdf/Boundary_Scalar_Obstruction_Rigidity-1.pdf`
  - Likely feeds claims 4.1-5.2 and 7.1-8.1: scalar residues, boundary contact
    volume, and obstruction-to-normalization rigidity.
  - Claim table: [claims.md](../papers/boundary-scalar-obstruction-rigidity/claims.md).
  - Lean map: [lean.md](../papers/boundary-scalar-obstruction-rigidity/lean.md).
- `../papers/global-bergman-rigidity/pdf/Global_Bergman_Rigidity-1.pdf`
  - Likely feeds claims 10.1-13.1: Bergman rigidity, global ball
    identification, and the final canonical `CH^2` conclusion.
  - Claim table: [claims.md](../papers/global-bergman-rigidity/claims.md).
  - Lean map: [lean.md](../papers/global-bergman-rigidity/lean.md).
- `../papers/scalar-obstruction-rigidity/pdf/Rigidity_of_Berman-1.pdf`
  - Likely feeds the Bergman/Kahler rigidity layer. The filename says
    "Berman"; verify whether that is intentional or a filename typo before
    transcribing citations.
  - Claim table: [claims.md](../papers/scalar-obstruction-rigidity/claims.md).
  - Lean map: [lean.md](../papers/scalar-obstruction-rigidity/lean.md).

## Downstream Cosmology Sources

- `../papers/finite-boundary-load-cosmological-rebranching/pdf/finite_boundary_load_and_cosmological_rebranching.pdf`
  - Develops the single-branch `S^3` boundary/contact load, radius-selection
    law, and metric-branch release interpretation.
  - Claim table:
    [claims.md](../papers/finite-boundary-load-cosmological-rebranching/claims.md).
  - Lean map:
    [lean.md](../papers/finite-boundary-load-cosmological-rebranching/lean.md).
- `../papers/manyverse-reorigin-covering/pdf/manyverse_from_drk.pdf`
  - Adds persistent reorigin nodes, finite-multiplicity radiation/contact
    covering, and low-mode boundary-imprint conjectures.
  - Claim table:
    [claims.md](../papers/manyverse-reorigin-covering/claims.md).
  - Lean map:
    [lean.md](../papers/manyverse-reorigin-covering/lean.md).
- `../papers/inflation-s3-gate/pdf/inflation_from_drk.pdf`
  - Isolates inflation as the pre-radiative `S^3`-only gate that permits
    external support without direct photon inheritance.
  - Claim table:
    [claims.md](../papers/inflation-s3-gate/claims.md).
  - Lean map:
    [lean.md](../papers/inflation-s3-gate/lean.md).

## Formalization Use

1. Extract each paper's theorem inventory into its paper-local `claims.md`.
2. Cross-link each extracted theorem to the Fixed Point Law dependency table.
3. Promote reusable analytic and geometric primitives into `Drk.Upstream` only
   after they are no longer paper-specific.

## Downstream Working Papers

- `../papers/u2-stabilizer-selection/pdf/u2_stabilizer_selection.pdf`
  - Immediate downstream stabilizer paper: imports the FPL `CH^2` selection
    theorem and proves that the primitive finite Hermitian local reproduction
    datum has full compact automorphism group `U(2)`.
  - Claim table: [claims.md](../papers/u2-stabilizer-selection/claims.md).
  - Lean map: [lean.md](../papers/u2-stabilizer-selection/lean.md).
