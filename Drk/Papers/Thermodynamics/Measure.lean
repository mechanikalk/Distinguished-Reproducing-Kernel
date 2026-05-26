import Drk.Papers.Thermodynamics.Constants
import Drk.Papers.NoFreeParameters

/-!
# Thermodynamics: Exact-Normalized Measure And Saturation

Section 5 shell-growth and saturation-value interfaces.
-/

namespace Drk
namespace Thermodynamics

universe u v

/-- Exact-normalized shell-growth data from Theorem 5.4.

The exact branch itself is the canonical `CH^2` package from FPL; this
thermodynamics layer only records the remaining shell-growth calculation. -/
structure ExactNormalizedMeasureData (P : ReproductionProblem) where
  canonical : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P
  shellExponent : Nat
  shellExponent_eq_three : shellExponent = 3
  shellGrowth : ℝ
  shellGrowth_eq_two : shellGrowth = 2

namespace ExactNormalizedMeasureData

variable {P : ReproductionProblem} (D : ExactNormalizedMeasureData.{u, v} P)

/-- The exact-normalized contrast-shell Jacobian has growth exponent `2`. -/
theorem exact_shell_growth_eq_two : D.shellGrowth = 2 :=
  D.shellGrowth_eq_two

/-- The exact-normalized shell-growth value agrees with the named saturation
constant. -/
theorem shellGrowth_eq_betaSat : D.shellGrowth = betaSat := by
  rw [D.shellGrowth_eq_two]
  exact betaSat_eq_two.symm

/-- The exact-normalized shell exponent in complex dimension two is `3`. -/
theorem exact_shell_exponent_eq_three : D.shellExponent = 3 :=
  D.shellExponent_eq_three

end ExactNormalizedMeasureData

/-- The Section 5 saturation computation as a data-carrying package. -/
structure ExactSaturationData (P : ReproductionProblem) where
  measure : ExactNormalizedMeasureData.{u, v} P
  betaSatValue : ℝ
  betaSat_eq_shellGrowth : betaSatValue = measure.shellGrowth

namespace ExactSaturationData

variable {P : ReproductionProblem} (D : ExactSaturationData.{u, v} P)

/-- Theorem 5.5: the selected saturation value is exactly `2`. -/
theorem betaSatValue_eq_two : D.betaSatValue = 2 := by
  rw [D.betaSat_eq_shellGrowth, D.measure.shellGrowth_eq_two]

/-- The paper's named saturation value agrees with the canonical constant
`betaSat`. -/
theorem betaSatValue_eq_betaSat : D.betaSatValue = betaSat := by
  rw [D.betaSatValue_eq_two]
  exact betaSat_eq_two.symm

/-- The admissible inverse-temperature regime can be read using the saturation
value carried by this exact-saturation package. -/
theorem admissibleBeta_iff_betaSatValue_lt {β : ℝ} :
    AdmissibleBeta β ↔ D.betaSatValue < β := by
  rw [D.betaSatValue_eq_betaSat]
  rfl

end ExactSaturationData

end Thermodynamics
end Drk
