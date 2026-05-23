import Drk.Papers.Thermodynamics.Measure
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic

/-!
# Thermodynamics: Partition Function And Third-Law Entropy

Section 6 algebra for the exact partition denominator, positivity in the
admissible regime, and the third-law entropy limit interface.
-/

namespace Drk
namespace Thermodynamics

open Filter

/-- Denominator of the exact partition function in Proposition 6.2. -/
noncomputable def exactPartitionDenominator (β : ℝ) : ℝ :=
  ((3 * β) / 2 - 3) * ((3 * β) / 2 - 2)

/-- Exact partition function up to the positive normalization constant `C_Z`. -/
noncomputable def exactPartition (C_Z β : ℝ) : ℝ :=
  C_Z / exactPartitionDenominator β

/-- Logarithm of the exact partition function, with the positive constant kept
as a separate additive term. -/
noncomputable def exactLogPartition (C_Z β : ℝ) : ℝ :=
  Real.log C_Z - Real.log ((3 * β) / 2 - 3) -
    Real.log ((3 * β) / 2 - 2)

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

/-- Differentiating the closed-form exact log-partition recovers negative
mean energy. -/
theorem exactLogPartition_hasDerivAt {C_Z β : ℝ}
    (hβ : AdmissibleBeta β) :
    HasDerivAt (fun x => exactLogPartition C_Z x) (-(exactMeanEnergy β)) β := by
  have hβ' : 2 < β := by
    simpa [AdmissibleBeta, betaSat] using hβ
  have hleft_ne : (3 * β) / 2 - 3 ≠ 0 := by
    nlinarith [hβ']
  have hright_ne : (3 * β) / 2 - 2 ≠ 0 := by
    nlinarith [hβ']
  have hleft : HasDerivAt (fun x : ℝ => (3 * x) / 2 - 3) (3 / 2 : ℝ) β := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id β).const_mul (3 / 2 : ℝ)).sub_const 3)
  have hright : HasDerivAt (fun x : ℝ => (3 * x) / 2 - 2) (3 / 2 : ℝ) β := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id β).const_mul (3 / 2 : ℝ)).sub_const 2)
  have hlogLeft :
      HasDerivAt (fun x : ℝ => Real.log ((3 * x) / 2 - 3))
        ((3 / 2 : ℝ) / ((3 * β) / 2 - 3)) β := by
    simpa [div_eq_mul_inv] using hleft.log hleft_ne
  have hlogRight :
      HasDerivAt (fun x : ℝ => Real.log ((3 * x) / 2 - 2))
        ((3 / 2 : ℝ) / ((3 * β) / 2 - 2)) β := by
    simpa [div_eq_mul_inv] using hright.log hright_ne
  have h := ((hasDerivAt_const β (Real.log C_Z)).sub hlogLeft).sub hlogRight
  convert h using 1
  · simp [exactMeanEnergy]
    ring

/-- Paper-facing exact version of Lemma 3.2 for the closed-form partition
function from Proposition 6.2. -/
theorem exact_partition_differentiation {C_Z β : ℝ}
    (hβ : AdmissibleBeta β) :
    HasDerivAt (fun x => exactLogPartition C_Z x) (-(exactMeanEnergy β)) β :=
  exactLogPartition_hasDerivAt hβ

/-- In the admissible regime, the closed-form exact mean energy is positive. -/
theorem exactMeanEnergy_pos {β : ℝ} (hβ : AdmissibleBeta β) :
    0 < exactMeanEnergy β := by
  have hβ' : 2 < β := by
    simpa [AdmissibleBeta, betaSat] using hβ
  have h₁ : 0 < (3 * β) / 2 - 3 := by
    nlinarith [hβ']
  have h₂ : 0 < (3 * β) / 2 - 2 := by
    nlinarith [hβ']
  have hnum : 0 < (3 / 2 : ℝ) := by
    norm_num
  exact add_pos (div_pos hnum h₁) (div_pos hnum h₂)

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
