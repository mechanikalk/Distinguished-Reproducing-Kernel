# Companion Papers

These companion paper workspaces sit alongside the Fixed Point Law paper under
`../papers/`.  They should be used when expanding the formal claim table,
especially for scalar obstruction, Bergman rigidity, and global identification
steps.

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

## Formalization Use

1. Extract each paper's theorem inventory into its paper-local `claims.md`.
2. Cross-link each extracted theorem to the Fixed Point Law dependency table.
3. Promote reusable analytic and geometric primitives into `Drk.Upstream` only
   after they are no longer paper-specific.
