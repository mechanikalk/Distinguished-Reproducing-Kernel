import PrimeDirectEight
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.LinearCombination

/-!
# An obstruction to diagonal doubling in arbitrary dimension

A projective diagonal action on an eight-cycle forces ratios of diagonal
entries on the support to be eighth roots of unity. The common projective
scale cancels, so those ratios lie in the coordinate field even when the
entries themselves are arbitrary complex numbers. In a field without a square root
of two every eighth root has fourth power one.
-/

namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport

theorem fourth_of_eighth (K : Subfield ℂ) (no2 : ∀ u ∈ K, u^2 ≠ (2:ℂ))
    {r : ℂ} (hr : r ∈ K) (h : r ^ 8 = 1) : r ^ 4 = 1 := by
  have hs : (r ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h
  rcases sq_eq_one_iff.mp hs with h4 | h4
  · exact h4
  · exfalso
    apply no2 _ (K.sub_mem hr (K.pow_mem hr 3))
    linear_combination (r^2 - 2) * h4

section Diagonal

variable {A ι : Type*} (f : A → A) (v : A → ι → ℂ) (b : ι → ℂ)
    (step : ∀ P, ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i * v P i = t * v (f P) i)

include step in
theorem diagonal_iterate (k : ℕ) (P : A) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i ^ k * v P i = t * v (f^[k] P) i := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, fun i => by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, ht'⟩ := step (f^[k] P)
    refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
    intro i
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, h i, mul_left_comm, ht', mul_assoc]

include step in
/-- No assumption of finite dimension, or of invertibility away from the
orbit, is needed. Only the ratios between supported coordinates matter. -/
theorem diagonal_eight_four (K : Subfield ℂ) (no2 : ∀ u ∈ K, u^2 ≠ (2:ℂ))
    (hk : ∀ P i, v P i ∈ K)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (x : A) (hx : v x ≠ 0) (h8 : f^[8] x = x) : f^[4] x = x := by
  obtain ⟨t, ht, h⟩ := step x
  obtain ⟨s, hs, hs'⟩ := diagonal_iterate f v b step 8 x
  obtain ⟨u, hu, hu'⟩ := diagonal_iterate f v b step 4 x
  rw [h8] at hs'
  have power (i : ι) (hi : v x i ≠ 0) : b i ^ 8 = s := mul_right_cancel₀ hi (hs' i)
  obtain ⟨j, hj⟩ : ∃ j, v x j ≠ 0 := by
    by_contra! hzero
    exact hx (funext hzero)
  have hb : b j ≠ 0 := by
    intro he
    apply hs
    rw [← power j hj, he, zero_pow (by decide)]
  have fourth (i : ι) (hi : v x i ≠ 0) : b i ^ 4 = b j ^ 4 := by
    have hratio : b i / b j ∈ K := by
      have hr : b i / b j = (v (f x) i / v x i) / (v (f x) j / v x j) := by
        calc
          _ = (b i * v x i / v x i) / (b j * v x j / v x j) := by
            rw [mul_div_cancel_right₀ _ hi, mul_div_cancel_right₀ _ hj]
          _ = _ := by
            rw [h i, h j, mul_div_assoc t (v (f x) i) (v x i),
              mul_div_assoc t (v (f x) j) (v x j), mul_div_mul_left _ _ ht]
      rw [hr]
      exact K.div_mem (K.div_mem (hk _ _) (hk _ _)) (K.div_mem (hk _ _) (hk _ _))
    have heighth : (b i / b j) ^ 8 = 1 := by
      rw [div_pow, power i hi, power j hj, div_self hs]
    have hf := fourth_of_eighth K no2 hratio heighth
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 hb)] at hf
  apply sep _ _ (b j ^ 4 / u) (div_ne_zero (pow_ne_zero 4 hb) hu)
  funext i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, ← hu' i]
  by_cases hi : v x i = 0
  · rw [hi, mul_zero, mul_zero]
  · rw [fourth i hi]

end Diagonal

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Complex diagonal entries and point-dependent rescaling cannot realize
doubling on separating homogeneous vectors over this coordinate field. -/
theorem no_diagonal_double {ι : Type*} (K : Subfield ℂ) (no2 : ∀ u ∈ K, u^2 ≠ (2:ℂ))
    (v : P256.E.Point → ι → ℂ)
    (hk : ∀ P i, v P i ∈ K) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (b : ι → ℂ)
    (step : ∀ P, ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i * v P i = t * v ((2 : ℕ) • P) i) :
    False := by
  have hj : ∀ P, ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i ^ jump * v P i = t * v (F P) i :=
    diagonal_iterate (fun Q => (2 : ℕ) • Q) v b step jump
  exact four_not_return
    (diagonal_eight_four F v (fun i => b i ^ jump) hj K no2 hk sep basePoint (hn _) eight_return)

#print axioms fourth_of_eighth
#print axioms diagonal_iterate
#print axioms diagonal_eight_four
#print axioms no_diagonal_double

end CompactDualSpectrum.Direct

