import PrimeTwistTransition

/-!
# Exact counts for the curve and twist transition

The auxiliary permutation is the fractional linear change (x−2)/(x+2),
with its value at −2 set to 1. This bijection counts the two signs without
iterating over the field or using either elliptic group order.
-/

namespace CompactDualSpectrum.GridComparison.P256

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

noncomputable def ratioPerm : F ≃ F :=
  (Equiv.addRight 2).trans ((Equiv.inv F).trans
    ((Equiv.mulLeft₀ 4 (by decide +kernel)).trans (Equiv.subLeft 1)))

private theorem ratio_apply (x : F) : ratioPerm x = 1 - 4/(x+2) := by
  rw [div_eq_mul_inv]
  rfl

private theorem sign_comparison {x : F} (hx : x ≠ -2) :
    quadraticChar F (ratioPerm x) = splitSign x := by
  have hn : x + 2 ≠ 0 := fun he => hx (eq_neg_of_add_eq_zero_left he)
  have he : ratioPerm x * (x+2)^2 = x^2-4 := by
    rw [ratio_apply]
    field_simp
    ring
  rw [splitSign, ← he, map_mul, quadraticChar_sq_one' hn, mul_one]

private theorem signed_total : ∑ x : F, splitSign x = -1 := by
  have h (x : F) :
      quadraticChar F (ratioPerm x) = splitSign x + if x = -2 then (1 : ℤ) else 0 := by
    by_cases hx : x = -2
    · rw [hx, if_pos rfl, ratio_apply, neg_add_cancel, div_zero, sub_zero, map_one,
        splitSign, show (-2 : F)^2 - 4 = 0 by decide +kernel, quadraticChar_zero, zero_add]
    · rw [if_neg hx, add_zero, sign_comparison hx]
  have h2 : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide +kernel
  have he := ratioPerm.sum_comp (quadraticChar F)
  simp_rw [h] at he
  rw [Finset.sum_add_distrib, quadraticChar_sum_zero h2, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)] at he
  exact eq_neg_of_add_eq_zero_left he

open Finset

/-- Exactly (p−1)/2 x-coordinates switch between the two curves,
while (p−3)/2 stay on the same side. Both poles are excluded. -/
theorem transition_counts :
    #{x : F | x^2 ≠ 4 ∧ side (transition x) ≠ side x} = (pR-1)/2 ∧
    #{x : F | x^2 ≠ 4 ∧ side (transition x) = side x} = (pR-3)/2 := by
  let A := univ.filter fun x : F => x^2 ≠ 4 ∧ side (transition x) ≠ side x
  let B := univ.filter fun x : F => x^2 ≠ 4 ∧ side (transition x) = side x
  have hp : (2 : F) ≠ -2 := by decide +kernel
  have he (x : F) :
      ((if x ∈ A then (1 : ℤ) else 0) + (if x ∈ B then 1 else 0)
        + (if x = 2 then 1 else 0) + (if x = -2 then 1 else 0) = 1) ∧
      ((if x ∈ B then (1 : ℤ) else 0) - (if x ∈ A then 1 else 0) = splitSign x) := by
    simp only [A, B, mem_filter, mem_univ, true_and]
    by_cases hx : x^2 = 4
    · simp only [splitSign, hx, ne_eq, not_true_eq_false, false_and, if_false,
        sub_self, quadraticChar_zero]
      have ht := sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans
        (show (4 : F) = 2^2 by decide +kernel))
      rcases ht with rfl | rfl <;> simp [hp, hp.symm]
    · have hplus : x ≠ 2 := by rintro rfl; exact hx (by decide +kernel)
      have hminus : x ≠ -2 := by rintro rfl; exact hx (by decide +kernel)
      have hd : splitSign x = 1 ∨ splitSign x = -1 :=
        quadraticChar_dichotomy (sub_ne_zero.mpr hx)
      rw [transition_law hx]
      rcases hd with hd | hd <;> rcases side_sign x with hs | hs <;>
        norm_num [hplus, hminus, hx, hd, hs]
  have hsum := sum_congr (s₁ := (univ : Finset F)) rfl (fun x _ => (he x).1)
  have hdiff := sum_congr (s₁ := (univ : Finset F)) rfl (fun x _ => (he x).2)
  rw [sum_sub_distrib, signed_total] at hdiff
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ,
    if_true] at hsum hdiff
  change A.card = (pR-1)/2 ∧ B.card = (pR-3)/2
  omega

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.transition_counts
