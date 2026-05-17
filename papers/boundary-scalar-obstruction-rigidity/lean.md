# Lean Map: Boundary Scalar-Obstruction Rigidity

Canonical Lean modules for this companion paper live under
`Drk/Papers/BoundaryScalarObstruction`.

- `Drk.Papers.BoundaryScalarObstruction`
- `Drk.Papers.BoundaryScalarObstruction.Basic`
- `Drk.Papers.BoundaryScalarObstruction.AxisModel`
- `Drk.Papers.BoundaryScalarObstruction.Factorization`
- `Drk.Papers.BoundaryScalarObstruction.OffDiagonal`
- `Drk.Papers.BoundaryScalarObstruction.PowerLaw`

The paper also depends on shared primitives in `Drk.Papers.Common` and
upstream candidates in `Drk.Upstream`.

## Section Map

- Pure scalar boundary obstruction:
  `BoundaryAngularData`, `BoundaryContactResidue`,
  `BoundaryContactVolumeNormalization`.
- Standard contact-volume data:
  `StandardContactVolumeData`.
- Off-diagonal deformation factor:
  `OffDiagonalBoundaryFactorFormula`.
- Two-axis/non-radial witness:
  `NonRadialWitness`, `TwoAxisFrame`, `AxisModel`.
- Boundary factorization and power-law selection:
  `Factorization.lean`, `PowerLaw.lean`.
- Boundary scalar-obstruction rigidity:
  the deformation-constant and no-nonradial-residue routes exported by
  `Drk.Papers.BoundaryScalarObstruction`.
