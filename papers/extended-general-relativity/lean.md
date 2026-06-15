# Lean Map

No standalone Lean module has been assigned yet for this manuscript.

Expected eventual module:

- `Drk.Papers.ExtendedGeneralRelativity`

Likely upstream dependencies:

- `Drk.Papers.Common.Reproduction`
- `Drk.Papers.GeneralizedForces`
- `Drk.Papers.OriginEnergyTimeMomentumMass`
- `Drk.Papers.DarkClosureLoadSecondOrderThetaResponse`
- `Drk.Papers.GravitationalStructure`
- `Drk.Papers.EinsteinSpacetime`

First formalization targets:

- a sector type or index family for `q`, `u`, `A`, and `Theta`;
- response hierarchy interfaces for `R_a`, `H_ab`, and `T_abc`, imported from
  the sectoral response calculus rather than redefined;
- an explicit symmetry/commutation hypothesis for reading `H_ab` and `H_ba`
  as the same block;
- radial-row data for `R_Theta`, `H_Theta a`, and `T_Theta ab`;
- a covariant metric representative structure with source map `Pi_cov`;
- an aggregate `EGRSource` object whose channels include `Theta`,
  `ThetaTheta`, `qTheta`, `uTheta`, `ATheta`, and selected third-order mixed
  blocks;
- a projected-conservation predicate for the total representative source;
- a truncation theorem stating that keeping only the `R_Theta` representative
  recovers the ordinary Einstein-source representative under the usual
  normalization;
- an exterior-form representative package only after the tensor representative
  and conservation interface are stable;
- a classification table for standard extended-gravity families as
  representative slots, explicitly marked as anatomical rather than exact
  equivalence.

Formalization guardrails:

- do not promote physical interpretation rows, such as direct phase-radial
  coupling or null-boundary suppression, into theorem statements before their
  representative maps are specified;
- keep `kappa_K` / `bar G_K` as projection-calibration data, not as an
  independently postulated coupling;
- treat individual source channels as exchangeable components of a conserved
  total representative unless a stronger channel-level conservation theorem is
  proved.
