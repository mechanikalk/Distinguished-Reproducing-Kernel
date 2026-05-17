# Lean Map: Scalar-Obstruction Rigidity

Canonical Lean modules for this companion paper live under
`Drk/Papers/ScalarObstructionRigidity`.

- `Drk.Papers.ScalarObstructionRigidity`
- `Drk.Papers.ScalarObstructionRigidity.Basic`
- `Drk.Papers.ScalarObstructionRigidity.SphericalAverage`

Shared reproduction and boundary-layer infrastructure is imported from
`Drk.Papers.Common` as needed.

## Section Map

- Background family and dimension assumptions:
  `BergmanBranchDimensionData`.
- Radial trace asymptotic:
  `RadialTraceBoundaryData`, `RadialTraceBoundaryAsymptotic`.
- Cutoff moment ratio:
  `CutoffMomentData`, `CutoffMomentSphericalAverage`,
  `Drk.Papers.ScalarObstructionRigidity.SphericalAverage`.
- Mixed-coefficient witnesses and first-variation nonconstancy:
  `NonconstantFirstVariationData`, `NonconstantFirstVariation`.
- Local scalar-obstruction rigidity:
  the exported monomial and local-rigidity theorem route in
  `Drk.Papers.ScalarObstructionRigidity`.
