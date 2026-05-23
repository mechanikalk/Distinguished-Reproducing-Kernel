# Thermodynamics Lean Gap Ledger

This ledger separates Lean gaps that have been closed from analytic boundary
conditions that still enter as explicit interfaces.  A row in the second table
is not a hidden hole: it is a named hypothesis package whose fields must be
supplied by later measure/geometric formalization before the paper can be made
fully constructive from first principles.

## Closed In Lean

| Area | Evidence |
| --- | --- |
| Constants and regimes | `betaSat_eq_two`, `temperatureSat_eq_one_half`, `admissibleTemperature_inv_iff`, `admissibleTemperature_iff_of_temperature_eq_inv` |
| Exponential-family algebra | `ExponentialFamilyIdentityData.exponential_family_identity`, `DifferentialIdentityData.entropy_eq_beta_mul_U_add_logZ`, `DifferentialIdentityData.differential_identity_hasDerivAt` |
| Exact partition algebra | `exactPartitionDenominator_pos`, `exactPartition_pos`, `exactLogPartition_hasDerivAt`, `exact_partition_differentiation`, `exactMeanEnergy_pos` |
| Finite admissible evolution | `FiniteAdmissibleEvolutionKernel.evolveDensity_nonneg`, `FiniteAdmissibleEvolutionKernel.finiteTotalMass_evolveDensity_eq`, `FiniteAdmissibleEvolutionKernel.evolveProbabilityDensity_totalMass_eq_one` |
| Finite entropy monotonicity | `finiteEntropy`, `FiniteAdmissibleEvolutionKernel.row_entropy_le_entropy_evolveDensity`, `FiniteAdmissibleEvolutionKernel.finiteEntropy_le_evolveDensity`, `FiniteAdmissibleEvolutionKernel.finiteEntropy_le_evolveProbabilityDensity`; the Jensen step uses mathlib's `Real.concaveOn_negMulLog` |
| Measure-level evolution bridge | `MeasureAdmissibleEvolutionKernel.evolveDensity_nonneg_ae_of_admissible`, `MeasureAdmissibleEvolutionKernel.measureTotalMass_evolveDensity_eq`, `MeasureAdmissibleEvolutionKernel.measureTotalMass_evolveDensity_eq_one`, `MeasureAdmissibleEvolutionKernel.evolveProbabilityDensity_integral_density_eq_one`; the Fubini step uses mathlib's `MeasureTheory.integral_integral_swap` and `MeasureTheory.integral_mul_const` |
| Upstream exact branch | `Thermodynamics.FPL.globalCH2_complexDimension_forced`, `Thermodynamics.FPL.globalCH2_potential_eq_log_kernel_diagonal`, `Thermodynamics.FPL.globalCH2_normalizedBallMap_bijective`, `Thermodynamics.FPL.singleChannel_selectedChannel_exact`, `Thermodynamics.FPL.singleChannel_complexDimension_eq_two` |
| FPL canonical CH2 normalization | `Thermodynamics.FPL.canonicalCH2_complexDimension_forced`, `Thermodynamics.FPL.canonicalCH2_realDimension_eq_four`, `Thermodynamics.FPL.canonicalCH2_normalizedBallMap_bijective`, `Thermodynamics.FPL.canonicalCH2_boundaryContactResidue_standard`, `ExactNormalizedMeasureData.complexDimension_eq_two`, `ExactNormalizedMeasureData.realDimension_eq_four`, `ExactNormalizedMeasureData.normalizedBallMap_bijective`, `ExactNormalizedMeasureData.boundaryContactResidue_standard` |
| FPL exact CH2 profile | `Thermodynamics.FPL.closedForm_complexForm_kernel_eq_profile`, `Thermodynamics.FPL.closedForm_diagonalForm_kernel_diag_eq_profile`, `Thermodynamics.FPL.closedForm_diagonalForm_radius_eq`, `Thermodynamics.FPL.closedForm_diagonalForm_profile_eq`, `Thermodynamics.FPL.closedForm_kernel_eq_complexContrastProfile`, `Thermodynamics.FPL.closedForm_kernel_diag_eq_intrinsicRadiusProfile` |
| Saturation rewrites | `ExactNormalizedMeasureData.shellGrowth_eq_betaSat`, `ExactSaturationData.betaSatValue_eq_two`, `ExactSaturationData.betaSatValue_eq_betaSat`, `ExactSaturationData.admissibleBeta_iff_betaSatValue_lt` |
| Third-law wrappers | `ExactLargeBetaEntropyData.third_law_beta`, `ThirdLawInterpretationData.third_law_beta`, `ThirdLawInterpretationData.third_law_temperature` |
| Interpretation wrappers | `RawFirstLawInterpretationData.first_law_raw_hasDerivAt`, `SecondLawInterpretationData.second_law_entropy_le_of_le`, `ThirdLawInterpretationData.admissible_temperature_iff` |

## Remaining Analytic Interfaces

| Interface | Lean Location | What Must Eventually Supply It |
| --- | --- | --- |
| Measure-kernel stochasticity and product integrability | `MeasureAdmissibleEvolutionKernel` fields | Concrete measurability, product integrability, nonnegativity, and row/column stochasticity for the thermodynamic evolution kernel. The Fubini swap is now discharged by mathlib once `evolveDensity_integrable` is supplied. |
| Measure-level entropy monotonicity for the concrete model | `EntropyMonotonicityData.entropy_mono` | The finite-state Jensen theorem is closed. A future measure-level theorem should instantiate mathlib's `ConcaveOn.le_map_integral` or a data-processing theorem for the concrete evolution kernel. |
| Exact-normalized shell growth | `ExactNormalizedMeasureData.shellGrowth_eq_two` and `shellExponent_eq_three` | Geometric measure calculation for the exact-normalized realized measure. Saturation consequences are already proved from these fields. |
| Large-beta entropy asymptotic | `ExactLargeBetaEntropyData.normalizedEntropy_tendsto_zero` | Asymptotic analysis showing the exact-normalized entropy tends to zero after the paper's normalization. |

## Verification Gates

Run these after changing any thermodynamics Lean module:

```text
lake build Drk.Papers.Thermodynamics.Basic
lake build
git diff --check
```

For overlap audits, inspect the FPL and mathlib source modules directly rather
than searching by text, so duplicate interfaces are caught by reading the
neighboring theorem ladder.
