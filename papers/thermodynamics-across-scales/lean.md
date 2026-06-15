# Lean Map: Thermodynamics Across Scales

Planned canonical module:

- `Drk.Papers.Thermodynamics.AcrossScales`

No Lean declarations have been created for this paper yet.

Navier-Stokes handoff:

- The current dominant-balance intake uses the conservative
  `ThermodynamicsAcrossScalesDominanceAdapter` rather than treating the
  shell/core template as a concentration theorem.
- The missing formal target is the exact dominance template that feeds
  `ExactThermodynamicScaleDominance` while keeping
  `ExactThermodynamicConcentrationControl`,
  `ExactThermodynamicChannelSeparationAudit`, and
  `ExactThermodynamicCriticalChannelCoverageAudit` as separate theorem
  obligations.
