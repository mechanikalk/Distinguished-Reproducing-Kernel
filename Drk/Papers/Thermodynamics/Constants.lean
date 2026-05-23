import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Thermodynamics: Constants And Regimes

Canonical constants and admissible inverse-temperature/temperature regimes for
the exact-normalized thermodynamics paper.
-/

namespace Drk
namespace Thermodynamics

/-- The exact inverse-temperature saturation value selected on the
exact-normalized `CH^2` thermodynamic branch. -/
def betaSat : ℝ :=
  2

/-- The corresponding saturation temperature under `T = β⁻¹`. -/
noncomputable def temperatureSat : ℝ :=
  betaSat⁻¹

@[simp]
theorem betaSat_eq_two : betaSat = 2 :=
  rfl

@[simp]
theorem temperatureSat_eq_one_half : temperatureSat = (1 / 2 : ℝ) := by
  norm_num [temperatureSat, betaSat]

/-- The open canonical inverse-temperature regime from the paper. -/
def AdmissibleBeta (β : ℝ) : Prop :=
  betaSat < β

/-- The corresponding open temperature regime. -/
def AdmissibleTemperature (T : ℝ) : Prop :=
  0 < T ∧ T < temperatureSat

/-- Rewriting the admissible canonical side through `T = β⁻¹`. -/
theorem admissibleTemperature_inv_iff {β : ℝ} (hβ : 0 < β) :
    AdmissibleTemperature β⁻¹ ↔ AdmissibleBeta β := by
  constructor
  · intro hT
    have hlt : β⁻¹ < (2 : ℝ)⁻¹ := by
      simpa [temperatureSat, betaSat] using hT.2
    exact (inv_lt_inv₀ hβ (by norm_num : (0 : ℝ) < 2)).mp hlt
  · intro hβsat
    constructor
    · exact inv_pos.mpr hβ
    · have hlt : β⁻¹ < (2 : ℝ)⁻¹ :=
        (inv_lt_inv₀ hβ (by norm_num : (0 : ℝ) < 2)).mpr hβsat
      simpa [temperatureSat, betaSat] using hlt

/-- Paper-facing form of the canonical regime equivalence. -/
theorem admissibleTemperature_iff_of_temperature_eq_inv
    {β T : ℝ} (hβ : 0 < β) (hT : T = β⁻¹) :
    AdmissibleTemperature T ↔ AdmissibleBeta β := by
  subst T
  exact admissibleTemperature_inv_iff hβ

end Thermodynamics
end Drk
