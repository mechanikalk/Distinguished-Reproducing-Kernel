# Claim And Dependency Table

Source PDF: `pdf/Thermodynamics_Laws_as_Mathematical_Identities-9 (3).pdf`

This table starts the formal intake for the thermodynamics extension paper.
The first Lean pass records the theorem-bearing interfaces and proves the
algebraic consequences that do not require new measure theory.

| ID | Paper Statement | Informal Role | Likely Lean Target | Status |
| --- | --- | --- | --- | --- |
| 1.1 | Imported upstream input: exact non-projective closure selects canonical `CH^2`, normalized overlap, contrast, and diagonal exactness. | Import boundary from FPL theorem ladder. | `ImportedExactBranchData`, `ImportedExactBranchData.energy_eq_zero_iff`, `ImportedExactBranchData.realDimension_eq_four` | structured first-pass carrier |
| 3.1 | Exponential-family identity `H(β) = β U(β) + log Z_*(β)`. | Formal entropy identity from normalized one-point family. | `ExponentialFamilyIdentityData.exponential_family_identity` | proved from expansion plus mass normalization |
| 3.2 | Partition differentiation: `d/dβ log Z_*(β) = -U(β)`. | Differentiation-under-integral interface. | `DifferentialIdentityData.log_partition_deriv` | stored analytic input |
| 3.3 | Differential identity `dH/dβ = β dU/dβ`. | Formal first-law backbone before interpretation. | `DifferentialIdentityData.differential_identity_hasDerivAt` | proved from 3.1 and 3.2 package |
| 4.1 | Admissible evolution kernel is doubly stochastic. | Markov/evolution interface over exact-normalized measure. | pending richer kernel package | not started |
| 4.3 | Preservation of normalization under admissible evolution. | Mass preservation. | `MassPreservationData.evolvedMass_eq_one` | proved for Fubini-reduced scalar package |
| 4.5 | Entropy monotonicity under admissible evolution. | Second-law formal backbone. | `EntropyMonotonicityData.entropy_le_of_le` | structured first-pass carrier |
| 5.1 | Exact one-point contrast profile on ball model. | Closed-form energy profile. | `ExactCH2ProfileData.exact_one_point_contrast_profile` | structured first-pass carrier |
| 5.2 | Exact radial distance and asymptotic slope. | Radial profile and large-radius slope. | `ExactCH2ProfileData.exact_radial_contrast_profile`, `ExactCH2ProfileData.asymptoticSlope_eq_three_halves` | structured first-pass carrier |
| 5.4 | Exact-normalized thermodynamic measure has shell growth `e^{2R}`. | Imported exact-normalization/shell-growth input. | `ExactNormalizedMeasureData.exact_shell_growth_eq_two` | structured first-pass carrier |
| 5.5 | Exact saturation value `β_sat = 2`. | Critical inverse-temperature value. | `betaSat`, `ExactSaturationData.betaSatValue_eq_two` | proved from shell-growth package |
| 5.6 | Canonical family exists exactly for `β > 2`. | Admissible canonical inverse-temperature regime. | `AdmissibleBeta`, `exactPartitionDenominator_pos` | first algebraic domain facts proved |
| 6.2 | Exact partition function denominator. | Beta-integral closed form. | `exactPartitionDenominator`, `exactPartition`, `exactPartition_pos` | denominator positivity and partition positivity proved |
| 6.3 | Exact large-`β` entropy asymptotics. | Third-law normalization input. | `ExactLargeBetaEntropyData` | stored asymptotic input |
| 6.4 | Exact-normalized equilibrium entropy `S_*(β)`. | Renormalized entropy definition. | `exactNormalizedEntropy`, `ExactLargeBetaEntropyData.normalizedEntropy` | defined |
| 6.5 | Third law on exact branch. | `S_*(β) -> 0` as `β -> ∞`. | `ExactLargeBetaEntropyData.third_law_beta` | proved from asymptotic package |
| 7.5 | First-law form after interpretation postulates. | Physical interpretation wrapper. | future interpretation package | not started |
| 7.7 | Second-law form after interpretation postulates. | Physical arrow-of-time wrapper. | future interpretation package | not started |
| 7.8 | Third-law form after interpretation postulates. | Temperature-side third law. | future interpretation package | not started |
| 7.9 | Saturation temperature `T_sat = 1/2`; canonical regime `0 < T < 1/2`. | Temperature rewrite. | `temperatureSat`, `admissibleTemperature_inv_iff`, `admissibleTemperature_iff_of_temperature_eq_inv` | proved |

## Maintenance Notes

- Keep measure-theoretic assumptions explicit until the exact-normalized
  measure and integration layer is formalized.
- The current Lean layer intentionally proves the algebraic and differential
  cancellation statements while packaging the analytic inputs.
- Next useful target: replace `MassPreservationData` with an actual
  measure/kernel interface for admissible evolution.
