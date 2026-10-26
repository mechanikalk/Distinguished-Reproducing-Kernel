import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact algebra of the rational heat profiles obtained from the native section
indices. The profiles here are scalar functions, not assertions about infinite
operator traces. These checked rational identities retain the native energy
indices and their finite algebra, without assigning an arithmetic spectral
parameter or an infinite-dimensional determinant.
-/

noncomputable section
namespace Drk.FPL.NativeArithmeticReadout

/-- The total-degree energy of the native two-index monomial basis. -/
def totalEnergy (m l : ℕ) : ℕ := m + l + 2

/-- The same energy on one strict triangular half of the two-index basis. -/
def triangularEnergy (m d : ℕ) : ℕ := 2 * m + d + 3

-- Review role: BRIDGE | NativeArithmeticReadout.totalEnergy_swap
theorem totalEnergy_swap (m l : ℕ) : totalEnergy m l = totalEnergy l m := by
  unfold totalEnergy
  ring

-- Review role: BRIDGE | NativeArithmeticReadout.totalEnergy_diagonal
theorem totalEnergy_diagonal (m : ℕ) : totalEnergy m m = 2 * (m + 1) := by
  unfold totalEnergy
  ring

-- Review role: BRIDGE | NativeArithmeticReadout.totalEnergy_upper_triangle
theorem totalEnergy_upper_triangle (m d : ℕ) :
    totalEnergy m (m + d + 1) = triangularEnergy m d := by
  unfold totalEnergy triangularEnergy
  ring

-- Review role: BRIDGE | NativeArithmeticReadout.totalEnergy_lower_triangle
theorem totalEnergy_lower_triangle (m d : ℕ) :
    totalEnergy (m + d + 1) m = triangularEnergy m d := by
  rw [totalEnergy_swap, totalEnergy_upper_triangle]

-- Review role: BRIDGE | NativeArithmeticReadout.totalEnergy_diagonal_shift
theorem totalEnergy_diagonal_shift (m : ℕ) : totalEnergy m m - 1 = 2 * m + 1 := by
  rw [totalEnergy_diagonal]
  omega

/-- Total-degree shifted heat profile. -/
def totalProfile (q : ℝ) : ℝ := q ^ 2 / (1 - q) ^ 2

/-- Weighted-degree shifted heat profile. -/
def weightedProfile (q : ℝ) : ℝ := q ^ 3 / ((1 - q ^ 2) * (1 - q))

/-- The weighted-degree profile with half-return parity inserted. -/
def parityProfile (q : ℝ) : ℝ := q ^ 3 / ((1 + q ^ 2) * (1 + q))

/-- Positive-integer scalar heat profile. -/
def boseProfile (q : ℝ) : ℝ := q / (1 - q)

/-- Odd alternating scalar heat profile. -/
def betaProfile (q : ℝ) : ℝ := q / (1 + q ^ 2)

-- Review role: SUPPORT | NativeArithmeticReadout.denominators_positive
theorem denominators_positive (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    0 < 1 - q ∧ 0 < 1 - q ^ 2 ∧ 0 < 1 - q ^ 4 ∧
      0 < 1 + q ∧ 0 < 1 + q ^ 2 := by
  have hq2 : q ^ 2 < 1 := by
    have h := mul_lt_mul_of_pos_right hq1 hq
    nlinarith
  have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hq
  have hq4 : q ^ 4 < 1 := by
    have h := mul_lt_mul_of_pos_right hq2 hq2pos
    nlinarith [sq_nonneg q]
  exact ⟨sub_pos.mpr hq1, sub_pos.mpr hq2, sub_pos.mpr hq4,
    by linarith, by nlinarith [sq_nonneg q]⟩

-- Review role: MAIN | NativeArithmeticReadout.total_minus_twice_weighted
theorem total_minus_twice_weighted (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    totalProfile q - 2 * weightedProfile q = boseProfile (q ^ 2) := by
  obtain ⟨h1, h2, _, _, _⟩ := denominators_positive q hq hq1
  unfold totalProfile weightedProfile boseProfile
  field_simp [ne_of_gt h1, ne_of_gt h2]
  ring

-- Review role: MAIN | NativeArithmeticReadout.parity_extracts_beta
theorem parity_extracts_beta (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    boseProfile q - boseProfile (q ^ 2) - 2 * boseProfile (q ^ 4) -
      2 * parityProfile q = betaProfile q := by
  obtain ⟨h1, h2, h4, hp1, hp2⟩ := denominators_positive q hq hq1
  unfold boseProfile parityProfile betaProfile
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h4,
    ne_of_gt hp1, ne_of_gt hp2]
  ring

/-- The same extraction with the doubled-frequency Bose profile replaced by
the difference of the two native degree profiles. -/
-- Review role: MAIN | NativeArithmeticReadout.beta_from_native_profiles
theorem beta_from_native_profiles (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    boseProfile q - (totalProfile q - 2 * weightedProfile q) -
      2 * boseProfile (q ^ 4) - 2 * parityProfile q = betaProfile q := by
  rw [total_minus_twice_weighted q hq hq1, parity_extracts_beta q hq hq1]

-- Review role: BRIDGE | NativeArithmeticReadout.bose_profile_positive
theorem bose_profile_positive (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    0 < boseProfile q := div_pos hq (sub_pos.mpr hq1)

-- Review role: BRIDGE | NativeArithmeticReadout.beta_profile_positive
theorem beta_profile_positive (q : ℝ) (hq : 0 < q) :
    0 < betaProfile q := by
  apply div_pos hq
  nlinarith [sq_nonneg q]

end Drk.FPL.NativeArithmeticReadout
