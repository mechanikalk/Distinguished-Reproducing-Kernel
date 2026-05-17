# Lean Map: Global Bergman Rigidity

Canonical Lean modules for this companion paper live under
`Drk/Papers/GlobalBergmanRigidity`.

- `Drk.Papers.GlobalBergmanRigidity`
- `Drk.Papers.GlobalBergmanRigidity.Basic`

Boundary-rigidity inputs are imported through the boundary companion modules
when the global Taylor-path package needs them.

## Section Map

- Global Bergman power-law output:
  `BergmanPowerLawData`, `GlobalBergmanPowerLaw`.
- Radial-weight rigidity interface:
  global power-law packages consumed by the FPL ladder.
- Taylor-path induction:
  coefficient-correction and boundary-deformation interfaces in
  `Drk.Papers.GlobalBergmanRigidity.Basic`.
- Topology/domain package:
  `CompleteGlobalModel`, `SimplyConnectedGlobalModel`,
  `NormalizedBallModel`, and `GlobalCH2TopologyData`.
