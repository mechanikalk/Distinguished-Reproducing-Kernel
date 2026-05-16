# Companion Papers

These companion PDFs sit alongside the Fixed Point Law paper and should be used
when expanding the formal claim table, especially for scalar obstruction,
Bergman rigidity, and global identification steps.

## Sources

- `../source/companions/Boundary_Scalar_Obstruction_Rigidity-1.pdf`
  - Likely feeds claims 4.1-5.2 and 7.1-8.1: scalar residues, boundary contact
    volume, and obstruction-to-normalization rigidity.
  - Claim table: [boundary-scalar-obstruction-rigidity.md](companions/boundary-scalar-obstruction-rigidity.md).
- `../source/companions/Global_Bergman_Rigidity-1.pdf`
  - Likely feeds claims 10.1-13.1: Bergman rigidity, global ball
    identification, and the final canonical `CH^2` conclusion.
  - Claim table: [global-bergman-rigidity.md](companions/global-bergman-rigidity.md).
- `../source/companions/Rigidity_of_Berman-1.pdf`
  - Likely feeds the Bergman/Kahler rigidity layer. The filename says
    "Berman"; verify whether that is intentional or a filename typo before
    transcribing citations.
  - Claim table: [scalar-obstruction-rigidity.md](companions/scalar-obstruction-rigidity.md).

## Formalization Use

1. Extract each paper's theorem inventory into this directory as separate claim
   tables.
2. Cross-link each extracted theorem to the Fixed Point Law dependency table.
3. Promote reusable analytic and geometric primitives into `Drk.Upstream` only
   after they are no longer paper-specific.
