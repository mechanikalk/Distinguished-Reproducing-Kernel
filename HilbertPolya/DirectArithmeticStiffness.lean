import HilbertPolya.DiagonalDirichletBridge
import HilbertPolya.NoncompactRiccatiResolvent

/-!
Exact obstruction to one direct arithmetic-prefix identification.

The normalized odd and alternating prefixes are the finite diagonal readouts
with their common `2^z` factor removed. If one attempts to identify their
parameter with `casimir z`, the first nonconstant prefix already fails to
factor through that Casimir. Hence no fixed stiffness profile can produce
these raw prefixes as its canonical response. This uses no positivity or
arithmetic-zero hypothesis, and does not exclude other arithmetic matching
constructions or derive a relation between the two parameter roles.
-/

noncomputable section
namespace HilbertPolya.DirectArithmeticStiffness

open Finset
open HilbertPolya.DiagonalDirichletBridge
open HilbertPolya.ResponseJet
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactRiccatiResolvent

/-- The first `d+1` odd Dirichlet terms, with constant initial prefix one. -/
def normalizedOddPartial (z : ℂ) (d : ℕ) : ℂ :=
  oddDirichletPartial (fun n => (n : ℂ) ^ (-z)) (d + 1)

/-- The first `d+1` alternating odd terms from the quarter-return readout. -/
def normalizedBetaPartial (z : ℂ) (d : ℕ) : ℂ :=
  ∑ m ∈ range (d + 1), (-1 : ℂ) ^ m * ((2 * m + 1 : ℕ) : ℂ) ^ (-z)

@[simp] theorem normalizedOddPartial_zero (z : ℂ) :
    normalizedOddPartial z 0 = 1 := by
  simp [normalizedOddPartial, oddDirichletPartial]

@[simp] theorem normalizedBetaPartial_zero (z : ℂ) :
    normalizedBetaPartial z 0 = 1 := by
  simp [normalizedBetaPartial]

theorem normalizedOddPartial_one (z : ℂ) :
    normalizedOddPartial z 1 = 1 + (3 : ℂ) ^ (-z) := by
  norm_num [normalizedOddPartial, oddDirichletPartial, sum_range_succ]

theorem normalizedBetaPartial_one (z : ℂ) :
    normalizedBetaPartial z 1 = 1 - (3 : ℂ) ^ (-z) := by
  norm_num [normalizedBetaPartial, sum_range_succ]
  ring

/-- The normalization is tied to the actual finite diagonal readout. -/
theorem diagonalReadoutSum_eq_normalizedOdd (d : ℕ) (z : ℂ) :
    diagonalReadoutSum (d + 1) z = (2 : ℂ) ^ z * normalizedOddPartial z d :=
  diagonalReadoutSum_eq_odd (d + 1) z

/-- The signed normalization is tied to the actual quarter-return readout. -/
theorem diagonalReturnReadoutSum_eq_normalizedBeta (d : ℕ) (z : ℂ) :
    diagonalReturnReadoutSum (d + 1) z = (2 : ℂ) ^ z * normalizedBetaPartial z d :=
  diagonalReturnReadoutSum_eq_beta_partial (d + 1) z

/-- The reflected parameters used in the obstruction have one Casimir value. -/
theorem casimir_two_eq_casimir_neg_one :
    casimir (2 : ℂ) = 8 ∧ casimir (-1 : ℂ) = 8 := by
  constructor <;> norm_num [casimir]

/-- Exact first-prefix values at the two reflected parameters. -/
theorem normalizedOddPartial_one_values :
    normalizedOddPartial 2 1 = 10 / 9 ∧ normalizedOddPartial (-1) 1 = 4 := by
  constructor <;>
    norm_num [normalizedOddPartial_one, Complex.cpow_neg, Complex.cpow_ofNat]

/-- Exact first-prefix values for the alternating arithmetic readout. -/
theorem normalizedBetaPartial_one_values :
    normalizedBetaPartial 2 1 = 8 / 9 ∧ normalizedBetaPartial (-1) 1 = -2 := by
  constructor <;>
    norm_num [normalizedBetaPartial_one, Complex.cpow_neg, Complex.cpow_ofNat]

/-- The first flux equation of the proposed direct odd-prefix matching. -/
theorem direct_odd_stiffness_formula (z : ℂ) :
    reconstructedStiffness (normalizedOddPartial z) (casimir z) 0 =
      casimir z / (2 * (3 : ℂ) ^ (-z)) := by
  simp [reconstructedStiffness, projectorMomentSum, normalizedOddPartial_one]

/-- The signed prefix reverses the reconstructed first stiffness. -/
theorem direct_beta_stiffness_formula (z : ℂ) :
    reconstructedStiffness (normalizedBetaPartial z) (casimir z) 0 =
      -(casimir z / (2 * (3 : ℂ) ^ (-z))) := by
  simp [reconstructedStiffness, projectorMomentSum, normalizedBetaPartial_one, div_neg]

/-- Exact reconstructed values despite identical Casimir parameter eight. -/
theorem direct_odd_stiffness_at_two_and_neg_one :
    reconstructedStiffness (normalizedOddPartial 2) (casimir 2) 0 = 36 ∧
      reconstructedStiffness (normalizedOddPartial (-1)) (casimir (-1)) 0 = 4 / 3 := by
  constructor <;> rw [direct_odd_stiffness_formula] <;>
    norm_num [casimir, Complex.cpow_neg, Complex.cpow_ofNat]

/-- Exact alternating reconstructed values, both negative. -/
theorem direct_beta_stiffness_at_two_and_neg_one :
    reconstructedStiffness (normalizedBetaPartial 2) (casimir 2) 0 = -36 ∧
      reconstructedStiffness (normalizedBetaPartial (-1)) (casimir (-1)) 0 = -(4 / 3) := by
  constructor <;> rw [direct_beta_stiffness_formula] <;>
    norm_num [casimir, Complex.cpow_neg, Complex.cpow_ofNat]

/-- No single complex number is the first recovered stiffness of all odd
prefixes under the proposed substitution. -/
theorem direct_odd_stiffness_not_parameter_independent :
    ¬ ∃ a : ℂ, ∀ z : ℂ,
      reconstructedStiffness (normalizedOddPartial z) (casimir z) 0 = a := by
  rintro ⟨a, ha⟩
  obtain ⟨h2, hm1⟩ := direct_odd_stiffness_at_two_and_neg_one
  have h := (ha 2).trans (ha (-1)).symm
  rw [h2, hm1] at h
  norm_num at h

/-- The same parameter-independence obstruction for the signed prefixes. -/
theorem direct_beta_stiffness_not_parameter_independent :
    ¬ ∃ a : ℂ, ∀ z : ℂ,
      reconstructedStiffness (normalizedBetaPartial z) (casimir z) 0 = a := by
  rintro ⟨a, ha⟩
  obtain ⟨h2, hm1⟩ := direct_beta_stiffness_at_two_and_neg_one
  have h := (ha 2).trans (ha (-1)).symm
  rw [h2, hm1] at h
  norm_num at h

/-- Even the first odd prefix cannot be a function of the Casimir alone. -/
theorem odd_first_prefix_not_casimir_function :
    ¬ ∃ f : ℂ → ℂ, ∀ z : ℂ, f (casimir z) = normalizedOddPartial z 1 := by
  rintro ⟨f, hf⟩
  obtain ⟨hc2, hcm1⟩ := casimir_two_eq_casimir_neg_one
  have h2 := hf 2
  have hm1 := hf (-1)
  rw [hc2, normalizedOddPartial_one_values.1] at h2
  rw [hcm1, normalizedOddPartial_one_values.2] at hm1
  have h := h2.symm.trans hm1
  norm_num at h

/-- The signed first prefix also fails Casimir factorization. -/
theorem beta_first_prefix_not_casimir_function :
    ¬ ∃ f : ℂ → ℂ, ∀ z : ℂ, f (casimir z) = normalizedBetaPartial z 1 := by
  rintro ⟨f, hf⟩
  obtain ⟨hc2, hcm1⟩ := casimir_two_eq_casimir_neg_one
  have h2 := hf 2
  have hm1 := hf (-1)
  rw [hc2, normalizedBetaPartial_one_values.1] at h2
  rw [hcm1, normalizedBetaPartial_one_values.2] at hm1
  have h := h2.symm.trans hm1
  norm_num at h

/-- No canonical Casimir response with a fixed real stiffness profile can
equal either raw arithmetic prefix family. No positivity assumption is used. -/
theorem no_fixed_stiffness_for_direct_odd_or_beta (s : ℕ → ℝ) :
    (¬ ∀ z : ℂ, deformedResponse s (casimir z) = normalizedOddPartial z) ∧
      (¬ ∀ z : ℂ, deformedResponse s (casimir z) = normalizedBetaPartial z) := by
  constructor
  · intro h
    apply odd_first_prefix_not_casimir_function
    exact ⟨fun μ => deformedResponse s μ 1, fun z => congrFun (h z) 1⟩
  · intro h
    apply beta_first_prefix_not_casimir_function
    exact ⟨fun μ => deformedResponse s μ 1, fun z => congrFun (h z) 1⟩

end HilbertPolya.DirectArithmeticStiffness
