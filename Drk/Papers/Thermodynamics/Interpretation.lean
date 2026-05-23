import Drk.Papers.Thermodynamics.Constants
import Drk.Papers.Thermodynamics.Evolution
import Drk.Papers.Thermodynamics.ExponentialFamily
import Drk.Papers.Thermodynamics.Partition
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic

/-!
# Thermodynamics: Interpretation-Layer Wrappers

Section 7 records physical interpretation as explicit data, while the Lean
theorems continue to route through the formal Section 3-6 statements.
-/

namespace Drk
namespace Thermodynamics

open Filter
open scoped Topology

universe u

/-- Interpretation postulates for the raw equilibrium first-law form. -/
structure RawFirstLawInterpretationData where
  differential : DifferentialIdentityData
  temperature : ℝ -> ℝ
  temperature_eq_inv_beta : ∀ β, temperature β = β⁻¹

namespace RawFirstLawInterpretationData

variable (D : RawFirstLawInterpretationData)

/-- Corollary 7.5, formal derivative version:
`dH/dβ = β dU/dβ` is the raw first-law backbone before rewriting by `T = β⁻¹`.
-/
theorem first_law_raw_hasDerivAt (β : ℝ) :
    HasDerivAt D.differential.H (β * D.differential.Uderiv β) β :=
  D.differential.differential_identity_hasDerivAt β

/-- The stored temperature interpretation is exactly `T = β⁻¹`. -/
theorem temperature_eq_inv (β : ℝ) :
    D.temperature β = β⁻¹ :=
  D.temperature_eq_inv_beta β

end RawFirstLawInterpretationData

/-- Interpretation postulates for the dynamical second-law form. -/
structure SecondLawInterpretationData (Time : Type u) [Preorder Time] where
  monotonicity : EntropyMonotonicityData Time
  physicalEntropy : Time -> ℝ
  physicalEntropy_eq_raw : physicalEntropy = monotonicity.entropy

namespace SecondLawInterpretationData

variable {Time : Type u} [Preorder Time] (D : SecondLawInterpretationData Time)

/-- Corollary 7.7: admissible evolution is entropy-monotone after
interpretation of the raw monotone functional as physical entropy. -/
theorem second_law_entropy_le_of_le {t₁ t₂ : Time} (h : t₁ ≤ t₂) :
    D.physicalEntropy t₁ ≤ D.physicalEntropy t₂ := by
  rw [D.physicalEntropy_eq_raw]
  exact D.monotonicity.entropy_le_of_le h

end SecondLawInterpretationData

/-- Interpretation postulates for the third-law form. -/
structure ThirdLawInterpretationData where
  entropy : ExactLargeBetaEntropyData
  temperature : ℝ -> ℝ
  temperature_eq_inv_beta : ∀ β, temperature β = β⁻¹

namespace ThirdLawInterpretationData

variable (D : ThirdLawInterpretationData)

/-- Exact-normalized entropy rewritten as a function of temperature through
`β = T⁻¹`. -/
noncomputable def normalizedEntropyAtTemperature (T : ℝ) : ℝ :=
  ExactLargeBetaEntropyData.normalizedEntropy D.entropy T⁻¹

/-- Corollary 7.8, beta-side theorem: exact-normalized entropy vanishes in the
large-inverse-temperature limit. -/
theorem third_law_beta :
    Tendsto (ExactLargeBetaEntropyData.normalizedEntropy D.entropy) atTop (nhds 0) :=
  ExactLargeBetaEntropyData.third_law_beta D.entropy

/-- Corollary 7.8, temperature-side theorem: as `T → 0+`, the
exact-normalized entropy tends to zero. -/
theorem third_law_temperature :
    Tendsto (normalizedEntropyAtTemperature D) (𝓝[>] (0 : ℝ)) (nhds 0) := by
  simpa [normalizedEntropyAtTemperature] using
    (ThirdLawInterpretationData.third_law_beta D).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

/-- Corollary 7.9: the saturation temperature is exactly `1/2`. -/
theorem saturation_temperature_eq_one_half :
    temperatureSat = (1 / 2 : ℝ) :=
  temperatureSat_eq_one_half

/-- Corollary 7.9: `β > β_sat` rewrites to `0 < T < T_sat` under `T = β⁻¹`. -/
theorem admissible_temperature_iff
    {β : ℝ} (hβ : 0 < β) :
    AdmissibleTemperature (D.temperature β) ↔ AdmissibleBeta β := by
  rw [D.temperature_eq_inv_beta β]
  exact admissibleTemperature_inv_iff hβ

end ThirdLawInterpretationData

end Thermodynamics
end Drk
