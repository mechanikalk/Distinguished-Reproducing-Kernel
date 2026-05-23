# Lean Map: Thermodynamics

Canonical Lean modules for this paper live under `Drk/Papers/Thermodynamics`.

- `Drk.Papers.Thermodynamics`
- `Drk.Papers.Thermodynamics.Basic`
- `Drk.Papers.Thermodynamics.Constants`
- `Drk.Papers.Thermodynamics.Imported`
- `Drk.Papers.Thermodynamics.ExponentialFamily`
- `Drk.Papers.Thermodynamics.Evolution`
- `Drk.Papers.Thermodynamics.CH2Profile`
- `Drk.Papers.Thermodynamics.Measure`
- `Drk.Papers.Thermodynamics.Partition`
- `Drk.Papers.Thermodynamics.Interpretation`

Current declarations include:

- `Thermodynamics.betaSat`
- `Thermodynamics.temperatureSat`
- `Thermodynamics.AdmissibleBeta`
- `Thermodynamics.AdmissibleTemperature`
- `Thermodynamics.admissibleTemperature_inv_iff`
- `Thermodynamics.FPL.GlobalCH2IdentificationData`
- `Thermodynamics.FPL.CanonicalCH2NormalizationData`
- `Thermodynamics.FPL.SingleChannelExteriorAbsorptionData`
- `Thermodynamics.FPL.globalCH2_complexDimension_forced`
- `Thermodynamics.FPL.globalCH2_potential_eq_log_kernel_diagonal`
- `Thermodynamics.FPL.globalCH2_normalizedBallMap_bijective`
- `Thermodynamics.FPL.canonicalCH2_complexDimension_forced`
- `Thermodynamics.FPL.canonicalCH2_realDimension_eq_four`
- `Thermodynamics.FPL.canonicalCH2_normalizedBallMap_bijective`
- `Thermodynamics.FPL.canonicalCH2_boundaryContactResidue_standard`
- `Thermodynamics.FPL.singleChannel_selectedChannel_exact`
- `Thermodynamics.FPL.singleChannel_complexDimension_eq_two`
- `Thermodynamics.ExponentialFamilyIdentityData`
- `Thermodynamics.DifferentialIdentityData`
- `Thermodynamics.finiteTotalMass`
- `Thermodynamics.finiteEntropy`
- `Thermodynamics.FiniteProbabilityDensity`
- `Thermodynamics.FiniteAdmissibleEvolutionKernel`
- `Thermodynamics.FiniteAdmissibleEvolutionKernel.row_entropy_le_entropy_evolveDensity`
- `Thermodynamics.FiniteAdmissibleEvolutionKernel.finiteEntropy_le_evolveDensity`
- `Thermodynamics.FiniteAdmissibleEvolutionKernel.finiteEntropy_le_evolveProbabilityDensity`
- `Thermodynamics.MeasureProbabilityDensity`
- `Thermodynamics.MeasureAdmissibleEvolutionKernel`
- `Thermodynamics.MeasureAdmissibleEvolutionKernel.evolveDensity_integrable`
- `Thermodynamics.MeasureAdmissibleEvolutionKernel.measureTotalMass_evolveDensity_eq`
- `Thermodynamics.MassPreservationData`
- `Thermodynamics.EntropyMonotonicityData`
- `Thermodynamics.FPL.ClosedFormEuclideanIntrinsicRadialData`
- `Thermodynamics.FPL.closedForm_complexForm_kernel_eq_profile`
- `Thermodynamics.FPL.closedForm_diagonalForm_kernel_diag_eq_profile`
- `Thermodynamics.FPL.closedForm_diagonalForm_radius_eq`
- `Thermodynamics.FPL.closedForm_diagonalForm_profile_eq`
- `Thermodynamics.FPL.closedForm_kernel_eq_complexContrastProfile`
- `Thermodynamics.FPL.closedForm_kernel_diag_eq_intrinsicRadiusProfile`
- `Thermodynamics.ExactNormalizedMeasureData`
- `Thermodynamics.ExactNormalizedMeasureData.complexDimension_eq_two`
- `Thermodynamics.ExactNormalizedMeasureData.realDimension_eq_four`
- `Thermodynamics.ExactNormalizedMeasureData.normalizedBallMap_bijective`
- `Thermodynamics.ExactNormalizedMeasureData.boundaryContactResidue_standard`
- `Thermodynamics.ExactNormalizedMeasureData.shellGrowth_eq_betaSat`
- `Thermodynamics.ExactSaturationData`
- `Thermodynamics.ExactSaturationData.admissibleBeta_iff_betaSatValue_lt`
- `Thermodynamics.exactPartitionDenominator`
- `Thermodynamics.exactPartition`
- `Thermodynamics.exactLogPartition`
- `Thermodynamics.exactMeanEnergy`
- `Thermodynamics.exactLogPartition_hasDerivAt`
- `Thermodynamics.exact_partition_differentiation`
- `Thermodynamics.exactMeanEnergy_pos`
- `Thermodynamics.exactNormalizedEntropy`
- `Thermodynamics.ExactLargeBetaEntropyData`
- `Thermodynamics.RawFirstLawInterpretationData`
- `Thermodynamics.SecondLawInterpretationData`
- `Thermodynamics.ThirdLawInterpretationData`
- `Thermodynamics.ThirdLawInterpretationData.normalizedEntropyAtTemperature`
- `Thermodynamics.ThirdLawInterpretationData.third_law_temperature`

Shared upstream FPL selection inputs remain in:

- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.Common`

Mathlib inputs now used or identified for this paper:

- `Mathlib.Analysis.SpecialFunctions.Log.Deriv`: `HasDerivAt.log` for the
  exact closed-form log-partition derivative.
- `Mathlib.MeasureTheory.Integral.Prod`: `MeasureTheory.integral_integral_swap`
  and `MeasureTheory.integral_mul_const` for measure-level mass preservation.
- `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog`: `Real.negMulLog` and
  `Real.concaveOn_negMulLog` for finite Shannon entropy monotonicity.
- `Mathlib.Analysis.Calculus.ParametricIntegral`: dominated differentiation
  under the integral if a later non-closed-form partition theorem is desired.
- `Mathlib.Analysis.Convex.Jensen` and `Mathlib.Analysis.Convex.Integral`:
  finite and measure-level Jensen routes for entropy monotonicity.

The remaining analytic boundary is tracked in `gaps.md`.
