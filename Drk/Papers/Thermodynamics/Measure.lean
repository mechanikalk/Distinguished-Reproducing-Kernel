import Drk.Papers.Thermodynamics.Constants
import Drk.Papers.Thermodynamics.Imported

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
  canonical : FPL.CanonicalCH2NormalizationData.{u, v} P
  shellExponent : Nat
  shellExponent_eq_three : shellExponent = 3
  shellGrowth : ℝ
  shellGrowth_eq_two : shellGrowth = 2

namespace ExactNormalizedMeasureData

variable {P : ReproductionProblem} (D : ExactNormalizedMeasureData.{u, v} P)

/-- The complex dimension is read directly from the FPL canonical `CH^2`
normalization, not reintroduced as thermodynamics-local data. -/
def complexDimension : Nat :=
  D.canonical.globalIdentification.curvature.complexDimension

/-- FPL already proves that the exact branch has complex dimension two. -/
theorem complexDimension_eq_two : D.complexDimension = 2 := by
  simpa [complexDimension] using
    D.canonical.globalIdentification.curvature.complexDimension_forced

/-- The real dimension is read directly from the FPL canonical `CH^2`
normalization. -/
def realDimension : Nat :=
  D.canonical.realDimension

/-- FPL already proves that the canonical `CH^2` model has real dimension
four. -/
theorem realDimension_eq_four : D.realDimension = 4 := by
  simpa [realDimension] using
    NoFreeParameters.CanonicalCH2NormalizationData.realDimension_eq_four
      D.canonical

/-- The normalized Euclidean-ball coordinate map comes from FPL. -/
theorem normalizedBallMap_bijective :
    Function.Bijective
      D.canonical.globalIdentification.globalTopology.normalizedBallMap :=
  D.canonical.globalIdentification.globalTopology.normalizedBallMap_bijective

/-- The contact-volume normalization is the standard FPL boundary witness. -/
theorem boundaryContactResidue_standard :
    (D.canonical.globalIdentification.hyperbolicBergman.1.model).standardContactResidue.HasStandardContactVolume :=
  D.canonical.globalIdentification.hyperbolicBergman.1.contactResidue_standard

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
