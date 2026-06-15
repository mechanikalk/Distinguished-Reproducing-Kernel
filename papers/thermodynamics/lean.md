# Lean Map: Thermodynamics

Canonical Lean modules for this paper live under `Drk/Papers/Thermodynamics`.

- `Drk.Papers.Thermodynamics`
- `Drk.Papers.Thermodynamics.Basic`
- `Drk.Papers.Thermodynamics.Constants`
- `Drk.Papers.Thermodynamics.ExponentialFamily`
- `Drk.Papers.Thermodynamics.Evolution`
- `Drk.Papers.Thermodynamics.Measure`
- `Drk.Papers.Thermodynamics.Partition`
- `Drk.Papers.Thermodynamics.Interpretation`

Current declarations include:

- `Thermodynamics.betaSat`
- `Thermodynamics.temperatureSat`
- `Thermodynamics.AdmissibleBeta`
- `Thermodynamics.AdmissibleTemperature`
- `Thermodynamics.admissibleTemperature_inv_iff`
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
- `Thermodynamics.ExactNormalizedMeasureData`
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
- `NoFreeParameters.CurvatureNormalizationData.complexDimension_eq_two`
- `ReproductionGeometry.potential_eq_log_kernel_diagonal`
- `GlobalBergmanRigidity.GlobalCH2TopologyData.normalizedBallMap_bijective`
- `ChannelSelection.selectedChannel_exact`
- `NoFreeParameters.ExteriorAbsorptionData.complexDimension_eq_two`
- `NoFreeParameters.complexIntrinsicRadialForm_of_closedFormEuclideanBall`
- `NoFreeParameters.diagonalIntrinsicRadialForm_of_closedFormEuclideanBall`
- `BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model`
- `BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius`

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

Navier-Stokes handoff:

- The dominant-balance paper consumes this layer as
  `ExactThermodynamicFunctionalInheritance`,
  `ExactThermodynamicMonotonicity`,
  `ExactThermodynamicConcentrationControl`,
  `ExactThermodynamicConcentrationChannelAudit`, and
  `ExactThermodynamicCriticalChannelCoverageAudit`.
- The open theorem is not entropy monotonicity alone; it is the finite-interval
  fluid-sector concentration control for the selected continuation-critical
  channel, with exact-normalized provenance and no coarse-grained or
  subcritical-only proxy.
