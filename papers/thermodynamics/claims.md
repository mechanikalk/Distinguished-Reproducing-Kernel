# Claim And Dependency Table

Source PDF: `pdf/Thermodynamics_Laws_as_Mathematical_Identities-9 (3).pdf`

This table starts the formal intake for the thermodynamics extension paper.
The first Lean pass records the theorem-bearing interfaces and proves the
algebraic consequences that do not require new measure theory.

| ID | Paper Statement | Informal Role | Likely Lean Target | Status |
| --- | --- | --- | --- | --- |
| 1.1 | Imported upstream input: exact non-projective closure selects canonical `CH^2`, normalized overlap, contrast, and diagonal exactness. | Import boundary from FPL theorem ladder. | `NoFreeParameters.GlobalCH2IdentificationData`, `CurvatureNormalizationData.complexDimension_eq_two`, `ReproductionGeometry.potential_eq_log_kernel_diagonal`, `GlobalCH2TopologyData.normalizedBallMap_bijective`, `ChannelSelection.selectedChannel_exact`, `ExteriorAbsorptionData.complexDimension_eq_two` | direct references to existing FPL Lean fields and methods; thermodynamics-local branch carrier removed |
| 3.1 | Exponential-family identity `H(β) = β U(β) + log Z_*(β)`. | Formal entropy identity from normalized one-point family. | `ExponentialFamilyIdentityData.exponential_family_identity` | proved from expansion plus mass normalization |
| 3.2 | Partition differentiation: `d/dβ log Z_*(β) = -U(β)`. | Differentiation-under-integral interface and exact closed-form partition check. | `DifferentialIdentityData.log_partition_deriv`, `exact_partition_differentiation`, `exactLogPartition_hasDerivAt` | exact closed-form version proved; any later generic non-closed-form theorem should instantiate mathlib's parametric-integral derivative lemmas |
| 3.3 | Differential identity `dH/dβ = β dU/dβ`. | Formal first-law backbone before interpretation. | `DifferentialIdentityData.differential_identity_hasDerivAt` | proved from 3.1 and 3.2 package |
| 4.1 | Admissible evolution kernel is doubly stochastic. | Markov/evolution interface over exact-normalized measure. | `FiniteAdmissibleEvolutionKernel`, `MeasureAdmissibleEvolutionKernel`, `FiniteAdmissibleEvolutionKernel.column_stochastic`, `FiniteAdmissibleEvolutionKernel.row_stochastic`, `MeasureAdmissibleEvolutionKernel.column_stochastic_ae`, `MeasureAdmissibleEvolutionKernel.row_stochastic_ae` | finite-state theorem and measure-level interface added; measure-level stochasticity remains an explicit analytic input |
| 4.2 | Evolved density from an admissible kernel. | Finite-state and measure-level evolution models. | `FiniteProbabilityDensity`, `MeasureProbabilityDensity`, `FiniteAdmissibleEvolutionKernel.evolveDensity`, `FiniteAdmissibleEvolutionKernel.evolveDensity_nonneg`, `MeasureAdmissibleEvolutionKernel.evolveDensity`, `MeasureAdmissibleEvolutionKernel.evolveDensity_nonneg_ae_of_admissible` | finite and measure-level evolved-density interfaces proved from stated nonnegativity inputs |
| 4.3 | Preservation of normalization under admissible evolution. | Mass preservation. | `FiniteAdmissibleEvolutionKernel.finiteTotalMass_evolveDensity_eq`, `FiniteAdmissibleEvolutionKernel.finiteTotalMass_evolveDensity_eq_one`, `FiniteAdmissibleEvolutionKernel.evolveProbabilityDensity`, `FiniteAdmissibleEvolutionKernel.evolveProbabilityDensity_totalMass_eq_one`, `MeasureAdmissibleEvolutionKernel.evolveDensity_integrable`, `MeasureAdmissibleEvolutionKernel.measureTotalMass_evolveDensity_eq`, `MeasureAdmissibleEvolutionKernel.measureTotalMass_evolveDensity_eq_one`, `MeasureAdmissibleEvolutionKernel.evolveProbabilityDensity`, `MeasureAdmissibleEvolutionKernel.evolveProbabilityDensity_integral_density_eq_one`, `MassPreservationData.evolvedMass_eq_one` | finite probability-density constructor and measure-level constructor added; measure-level Fubini swap is proved using mathlib from product integrability plus column stochasticity |
| 4.5 | Entropy monotonicity under admissible evolution. | Second-law formal backbone. | `finiteEntropy`, `FiniteAdmissibleEvolutionKernel.row_entropy_le_entropy_evolveDensity`, `FiniteAdmissibleEvolutionKernel.finiteEntropy_le_evolveDensity`, `FiniteAdmissibleEvolutionKernel.finiteEntropy_le_evolveProbabilityDensity`, `EntropyMonotonicityData.entropy_le_of_le` | finite-state entropy monotonicity proved from mathlib `Real.concaveOn_negMulLog`; measure-level concrete entropy remains a later model-instantiation target |
| 5.1 | Exact one-point contrast profile on ball model. | Closed-form kernel/profile input for the thermodynamic energy profile. | `BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData`, `NoFreeParameters.complexIntrinsicRadialForm_of_closedFormEuclideanBall`, `ComplexIntrinsicRadialForm.kernel_eq_profile`, `BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model` | direct references to existing FPL closed-form contrast-profile Lean; thermodynamics-local profile carrier removed |
| 5.2 | Exact radial distance and intrinsic-radius profile. | Radial profile and large-radius input. | `NoFreeParameters.diagonalIntrinsicRadialForm_of_closedFormEuclideanBall`, `DiagonalIntrinsicRadialForm.kernel_diag_eq_profile`, `NoFreeParameters.intrinsicRadius`, `BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius` | direct references to existing FPL intrinsic-radius/profile Lean |
| 5.4 | Exact-normalized thermodynamic measure has shell growth `e^{2R}`. | Imported exact-normalization/shell-growth input. | `ExactNormalizedMeasureData.canonical`, `CanonicalCH2NormalizationData.realDimension_eq_four`, `GlobalCH2TopologyData.normalizedBallMap_bijective`, `ExactNormalizedMeasureData.exact_shell_growth_eq_two`, `ExactNormalizedMeasureData.shellGrowth_eq_betaSat` | canonical `CH^2` and contact-volume facts are read from the stored FPL canonical object; only shell-growth value is packaged as analytic input |
| 5.5 | Exact saturation value `β_sat = 2`. | Critical inverse-temperature value. | `betaSat`, `ExactSaturationData.betaSatValue_eq_two` | proved from shell-growth package |
| 5.6 | Canonical family exists exactly for `β > 2`. | Admissible canonical inverse-temperature regime. | `AdmissibleBeta`, `exactPartitionDenominator_pos`, `exactMeanEnergy_pos`, `ExactSaturationData.admissibleBeta_iff_betaSatValue_lt` | algebraic domain, energy positivity, and saturation-value rewrites proved |
| 6.2 | Exact partition function denominator. | Beta-integral closed form. | `exactPartitionDenominator`, `exactPartition`, `exactLogPartition`, `exactPartition_pos`, `exactLogPartition_hasDerivAt`, `exact_partition_differentiation`, `exactMeanEnergy_pos` | denominator positivity, partition positivity, mean-energy positivity, and closed-form log-partition derivative proved |
| 6.3 | Exact large-`β` entropy asymptotics. | Third-law normalization input. | `ExactLargeBetaEntropyData` | stored asymptotic input |
| 6.4 | Exact-normalized equilibrium entropy `S_*(β)`. | Renormalized entropy definition. | `exactNormalizedEntropy`, `ExactLargeBetaEntropyData.normalizedEntropy` | defined |
| 6.5 | Third law on exact branch. | `S_*(β) -> 0` as `β -> ∞`. | `ExactLargeBetaEntropyData.third_law_beta` | proved from asymptotic package |
| 7.5 | First-law form after interpretation postulates. | Physical interpretation wrapper. | `RawFirstLawInterpretationData.first_law_raw_hasDerivAt`, `RawFirstLawInterpretationData.temperature_eq_inv` | interpretation wrapper added |
| 7.7 | Second-law form after interpretation postulates. | Physical arrow-of-time wrapper. | `SecondLawInterpretationData.second_law_entropy_le_of_le` | interpretation wrapper added |
| 7.8 | Third-law form after interpretation postulates. | Temperature-side third law. | `ThirdLawInterpretationData.third_law_beta`, `ThirdLawInterpretationData.normalizedEntropyAtTemperature`, `ThirdLawInterpretationData.third_law_temperature` | beta-side and temperature-side interpretation wrappers proved from the exact asymptotic package |
| 7.9 | Saturation temperature `T_sat = 1/2`; canonical regime `0 < T < 1/2`. | Temperature rewrite. | `temperatureSat`, `admissibleTemperature_inv_iff`, `admissibleTemperature_iff_of_temperature_eq_inv`, `ThirdLawInterpretationData.saturation_temperature_eq_one_half`, `ThirdLawInterpretationData.admissible_temperature_iff` | proved |

## Maintenance Notes

- Navier-Stokes cross-paper target: the dominant-balance paper consumes this
  thermodynamics layer through `ExactThermodynamicConcentrationControl`,
  `ExactThermodynamicConcentrationChannelAudit`, and
  `ExactThermodynamicCriticalChannelCoverageAudit`.  The missing theorem is a
  finite-interval fluid-sector concentration estimate for the selected
  continuation-critical channel, derived from exact-normalized entropy/free
  energy and admissible evolution, with no subcritical-only or averaged
  coarse-grained replacement.
- Keep measure-theoretic assumptions explicit until the exact-normalized
  measure and integration layer is formalized.
- The current Lean layer intentionally proves the algebraic and differential
  cancellation statements while packaging the analytic inputs.
- The upstream branch and exact `CH^2` profile rows now reference the existing
  FPL Lean directly; do not reintroduce thermodynamics-local replacements for
  those theorem ladders.
- The finite-state admissible-kernel model and measure-level admissible-kernel
  bridge are now formalized.  Mathlib supplies the measure-level Fubini swap;
  mathlib also supplies the finite Shannon-entropy Jensen step.  The remaining
  analytic imports are the concrete realized measure,
  product-integrability/stochasticity of the exact thermodynamic kernel,
  shell-growth computation, and asymptotic entropy.
- The active gap ledger is `gaps.md`; use it as the checklist for replacing
  analytic interfaces with later concrete Lean proofs.
