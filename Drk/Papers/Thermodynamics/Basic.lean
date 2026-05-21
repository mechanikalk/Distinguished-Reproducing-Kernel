import Drk.Papers.NoFreeParameters
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Basic

/-!
# Thermodynamics: First Formal Layer

This file starts the Lean formalization of
`Exact Thermodynamic Laws on the Forced CH2 Geometry`.

The first pass follows the FPL project's existing pattern: hard analytic
inputs such as integral convergence, Jensen monotonicity, and the
exact-normalized shell computation enter as named data packages, while the
algebraic consequences and downstream accessors are proved in Lean.
-/

namespace Drk
namespace Thermodynamics

open Filter

universe u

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

/-- Imported exact-branch data used by the thermodynamics paper.

This packages Theorem 1.1 as consumed by the thermodynamic layer: a selected
base point, an inherited one-point energy/contrast profile, diagonal exactness,
and the already-proved complex dimension `2` of the exact branch.
-/
structure ImportedExactBranchData (Point : Type u) where
  basePoint : Point
  contrast : Point -> Point -> ℝ
  energy : Point -> ℝ
  energy_eq_contrast_base : ∀ A, energy A = contrast A basePoint
  energy_zero_iff_base : ∀ A, energy A = 0 ↔ A = basePoint
  complexDimension : Nat
  complexDimension_eq_two : complexDimension = 2

namespace ImportedExactBranchData

variable {Point : Type u} (D : ImportedExactBranchData Point)

/-- The inherited one-point energy is contrast from the distinguished point. -/
theorem onePointEnergy_eq_contrast (A : Point) :
    D.energy A = D.contrast A D.basePoint :=
  D.energy_eq_contrast_base A

/-- Exact normalized identity is diagonal, in one-point energy form. -/
theorem energy_eq_zero_iff (A : Point) :
    D.energy A = 0 ↔ A = D.basePoint :=
  D.energy_zero_iff_base A

/-- The exact branch has complex dimension two. -/
theorem complexDimension_forced :
    D.complexDimension = 2 :=
  D.complexDimension_eq_two

/-- Real dimension attached to the forced complex dimension. -/
def realDimension : Nat :=
  2 * D.complexDimension

/-- The exact branch has four real dimensions. -/
theorem realDimension_eq_four :
    D.realDimension = 4 := by
  simp [realDimension, D.complexDimension_eq_two]

end ImportedExactBranchData

/-- The algebraic expansion behind Theorem 3.1.

The integral calculation reduces to the stored expansion plus normalization of
the density mass.  This keeps the measure-theoretic part explicit while proving
the entropy identity as a reusable Lean theorem.
-/
structure ExponentialFamilyIdentityData where
  Z : ℝ -> ℝ
  U : ℝ -> ℝ
  H : ℝ -> ℝ
  mass : ℝ -> ℝ
  entropy_expand : ∀ β, H β = β * U β + Real.log (Z β) * mass β
  mass_eq_one : ∀ β, mass β = 1

namespace ExponentialFamilyIdentityData

variable (D : ExponentialFamilyIdentityData)

/-- Theorem 3.1: `H(β) = β U(β) + log Z(β)`. -/
theorem exponential_family_identity (β : ℝ) :
    D.H β = β * D.U β + Real.log (D.Z β) := by
  rw [D.entropy_expand β, D.mass_eq_one β, mul_one]

end ExponentialFamilyIdentityData

/-- Differentiable one-parameter family data for Theorem 3.3.

`log_partition_deriv` is Lemma 3.2, while `mean_energy_deriv` records the
differentiability of `U`.  The cancellation in `dH/dβ = β dU/dβ` is proved
below.
-/
structure DifferentialIdentityData where
  Z : ℝ -> ℝ
  U : ℝ -> ℝ
  H : ℝ -> ℝ
  Uderiv : ℝ -> ℝ
  entropy_identity : ∀ β, H β = β * U β + Real.log (Z β)
  log_partition_deriv :
    ∀ β, HasDerivAt (fun x => Real.log (Z x)) (-(U β)) β
  mean_energy_deriv : ∀ β, HasDerivAt U (Uderiv β) β

namespace DifferentialIdentityData

variable (D : DifferentialIdentityData)

/-- Theorem 3.3: differentiating the entropy identity cancels the `U` terms. -/
theorem differential_identity_hasDerivAt (β : ℝ) :
    HasDerivAt D.H (β * D.Uderiv β) β := by
  have hraw :
      HasDerivAt
        (fun x => x * D.U x + Real.log (D.Z x))
        ((D.U β + β * D.Uderiv β) + (-(D.U β))) β := by
    simpa [one_mul] using
      ((hasDerivAt_id β).mul (D.mean_energy_deriv β)).add
        (D.log_partition_deriv β)
  have hclean :
      HasDerivAt
        (fun x => x * D.U x + Real.log (D.Z x))
        (β * D.Uderiv β) β := by
    simpa [add_assoc, add_comm, add_left_comm] using hraw
  exact hclean.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => D.entropy_identity x)

end DifferentialIdentityData

/-- Fubini-reduced mass-preservation data for Proposition 4.3.

The actual integral/Fubini proof supplies the three scalar equalities below:
initial mass is one, the kernel column mass is one, and evolved mass factors
through those two quantities.
-/
structure MassPreservationData where
  initialMass : ℝ
  kernelColumnMass : ℝ
  evolvedMass : ℝ
  initialMass_eq_one : initialMass = 1
  kernelColumnMass_eq_one : kernelColumnMass = 1
  evolvedMass_eq : evolvedMass = initialMass * kernelColumnMass

namespace MassPreservationData

variable (D : MassPreservationData)

/-- Proposition 4.3: admissible evolution preserves normalization. -/
theorem evolvedMass_eq_one : D.evolvedMass = 1 := by
  rw [D.evolvedMass_eq, D.initialMass_eq_one, D.kernelColumnMass_eq_one, one_mul]

end MassPreservationData

/-- Monotonicity package for Theorem 4.5 after the Jensen/Markov-kernel
argument has been discharged. -/
structure EntropyMonotonicityData (Time : Type u) [Preorder Time] where
  entropy : Time -> ℝ
  entropy_mono : Monotone entropy

namespace EntropyMonotonicityData

variable {Time : Type u} [Preorder Time] (D : EntropyMonotonicityData Time)

/-- Theorem 4.5, composable-time form. -/
theorem entropy_le_of_le {t₁ t₂ : Time} (h : t₁ ≤ t₂) :
    D.entropy t₁ ≤ D.entropy t₂ :=
  D.entropy_mono h

end EntropyMonotonicityData

/-- Closed-form one-point profile data from Section 5. -/
structure ExactCH2ProfileData (Point : Type u) where
  rho : Point -> ℝ
  radius : Point -> ℝ
  energy : Point -> ℝ
  energy_eq_ball :
    ∀ z, energy z = -(3 / 2 : ℝ) * Real.log (1 - rho z ^ 2)
  energy_eq_radial :
    ∀ z, energy z = 3 * Real.log (Real.cosh (radius z / 2))
  asymptoticSlope : ℝ
  asymptoticSlope_eq : asymptoticSlope = (3 / 2 : ℝ)

namespace ExactCH2ProfileData

variable {Point : Type u} (D : ExactCH2ProfileData Point)

/-- Proposition 5.1: exact ball-model contrast profile. -/
theorem exact_one_point_contrast_profile (z : Point) :
    D.energy z = -(3 / 2 : ℝ) * Real.log (1 - D.rho z ^ 2) :=
  D.energy_eq_ball z

/-- Proposition 5.2: radial form of the same contrast profile. -/
theorem exact_radial_contrast_profile (z : Point) :
    D.energy z = 3 * Real.log (Real.cosh (D.radius z / 2)) :=
  D.energy_eq_radial z

/-- Proposition 5.2: asymptotic slope of `E(r)` is `3/2`. -/
theorem asymptoticSlope_eq_three_halves :
    D.asymptoticSlope = (3 / 2 : ℝ) :=
  D.asymptoticSlope_eq

end ExactCH2ProfileData

/-- Exact-normalized shell-growth data from Theorem 5.4. -/
structure ExactNormalizedMeasureData where
  complexDimension : Nat
  complexDimension_eq_two : complexDimension = 2
  shellExponent : Nat
  shellExponent_eq_three : shellExponent = 3
  shellGrowth : ℝ
  shellGrowth_eq_two : shellGrowth = 2

namespace ExactNormalizedMeasureData

variable (D : ExactNormalizedMeasureData)

/-- The exact-normalized contrast-shell Jacobian has growth exponent `2`. -/
theorem exact_shell_growth_eq_two : D.shellGrowth = 2 :=
  D.shellGrowth_eq_two

/-- The exact-normalized shell exponent in complex dimension two is `3`. -/
theorem exact_shell_exponent_eq_three : D.shellExponent = 3 :=
  D.shellExponent_eq_three

end ExactNormalizedMeasureData

/-- The Section 5 saturation computation as a data-carrying package. -/
structure ExactSaturationData where
  measure : ExactNormalizedMeasureData
  betaSatValue : ℝ
  betaSat_eq_shellGrowth : betaSatValue = measure.shellGrowth

namespace ExactSaturationData

variable (D : ExactSaturationData)

/-- Theorem 5.5: the selected saturation value is exactly `2`. -/
theorem betaSatValue_eq_two : D.betaSatValue = 2 := by
  rw [D.betaSat_eq_shellGrowth, D.measure.shellGrowth_eq_two]

/-- The paper's named saturation value agrees with the canonical constant
`betaSat`. -/
theorem betaSatValue_eq_betaSat : D.betaSatValue = betaSat := by
  rw [D.betaSatValue_eq_two]
  rfl

end ExactSaturationData

/-- Denominator of the exact partition function in Proposition 6.2. -/
noncomputable def exactPartitionDenominator (β : ℝ) : ℝ :=
  ((3 * β) / 2 - 3) * ((3 * β) / 2 - 2)

/-- Exact partition function up to the positive normalization constant `C_Z`. -/
noncomputable def exactPartition (C_Z β : ℝ) : ℝ :=
  C_Z / exactPartitionDenominator β

/-- Exact mean energy formula obtained by differentiating the partition
function. -/
noncomputable def exactMeanEnergy (β : ℝ) : ℝ :=
  (3 / 2 : ℝ) / ((3 * β) / 2 - 3) +
    (3 / 2 : ℝ) / ((3 * β) / 2 - 2)

/-- In the admissible regime `β > 2`, the exact partition denominator is
strictly positive. -/
theorem exactPartitionDenominator_pos {β : ℝ} (hβ : AdmissibleBeta β) :
    0 < exactPartitionDenominator β := by
  have hβ' : 2 < β := by
    simpa [AdmissibleBeta, betaSat] using hβ
  have h₁ : 0 < (3 * β) / 2 - 3 := by
    nlinarith [hβ']
  have h₂ : 0 < (3 * β) / 2 - 2 := by
    nlinarith [hβ']
  exact mul_pos h₁ h₂

/-- In the admissible regime, the exact partition denominator is nonzero. -/
theorem exactPartitionDenominator_ne_zero {β : ℝ} (hβ : AdmissibleBeta β) :
    exactPartitionDenominator β ≠ 0 :=
  ne_of_gt (exactPartitionDenominator_pos hβ)

/-- A positive normalization constant gives a positive exact partition
function throughout the admissible regime. -/
theorem exactPartition_pos {C_Z β : ℝ}
    (hC : 0 < C_Z) (hβ : AdmissibleBeta β) :
    0 < exactPartition C_Z β := by
  exact div_pos hC (exactPartitionDenominator_pos hβ)

/-- Exact-normalized equilibrium entropy from Definition 6.4. -/
noncomputable def exactNormalizedEntropy (H : ℝ -> ℝ) (Λ β : ℝ) : ℝ :=
  H β + 2 * Real.log β - Λ

/-- Large-`β` entropy package for Corollary 6.3 and Theorem 6.5. -/
structure ExactLargeBetaEntropyData where
  H : ℝ -> ℝ
  Lambda : ℝ
  normalizedEntropy_tendsto_zero :
    Tendsto (fun β => exactNormalizedEntropy H Lambda β) atTop (nhds 0)

namespace ExactLargeBetaEntropyData

variable (D : ExactLargeBetaEntropyData)

/-- The exact-normalized entropy function `S_*(β)`. -/
noncomputable def normalizedEntropy (β : ℝ) : ℝ :=
  exactNormalizedEntropy D.H D.Lambda β

/-- Theorem 6.5: the exact-normalized equilibrium entropy tends to zero as
`β → ∞`. -/
theorem third_law_beta :
    Tendsto (normalizedEntropy D) atTop (nhds 0) := by
  simpa [normalizedEntropy] using D.normalizedEntropy_tendsto_zero

end ExactLargeBetaEntropyData

end Thermodynamics
end Drk
