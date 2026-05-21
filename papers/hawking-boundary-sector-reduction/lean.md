# Lean Map: Hawking Boundary Sector Reduction

No canonical Lean modules exist yet for this working paper. A likely future location is:

`Drk.Papers.HawkingBoundaryReduction`

## Proposed Modules

- `Drk.Papers.HawkingBoundaryReduction.Basic`
  - imported exact closure data;
  - closure-compatible boundary chart;
  - compactness coordinate and boundary-collapse radius.

- `Drk.Papers.HawkingBoundaryReduction.Quotient`
  - boundary-accessible observables;
  - boundary-preserved equivalence relation;
  - quotient pushforward;
  - non-faithfulness criterion.

- `Drk.Papers.HawkingBoundaryReduction.Sectors`
  - boundary sector family;
  - sector weights;
  - canonical boundary exponential family.

- `Drk.Papers.HawkingBoundaryReduction.Correspondence`
  - physical correspondence postulates and corollaries.

## Shared Dependencies

- `Drk.Papers.Common` for quotient/pushforward primitives.
- FPL exact closure modules for `T_K(Σ)=K`, normalized overlap, contrast, and exact-normalized identity.
- Boundary compression/refinement machinery once promoted from companion papers.

