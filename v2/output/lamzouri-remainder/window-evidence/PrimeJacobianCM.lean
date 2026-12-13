import PrimeEndomorphismP256

/-!
# No primitive cube root in the P-256 Frobenius field

A rational linear combination of 1 and Frobenius covers coefficients with
arbitrary denominators, as required when changing an isogeny decomposition.
The proof uses the Frobenius polynomial and a single integer nonsquare check.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- A square root of −3 of the form a+vz with z² = −d forces d·v² = 3.
Multiplying by the conjugate expression gives a sum of squares over ℚ. -/
private theorem radical_constraint {K : Type*} [Field K] [CharZero K]
    (z : K) (d a v : ℚ) (hz : z^2 = -(d : K))
    (h : ((a : K) + (v : K)*z)^2 = -3) :
    d*v^2 = 3 := by
  have he : (a^2 + d*v^2 - 3)^2 + 12*a^2 = 0 := by
    apply Rat.cast_injective (α := K)
    push_cast
    rw [show (d : K) = -z^2 by rw [hz, neg_neg]]
    linear_combination (((a : K) - (v : K)*z)^2 + 3) * h
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num : (0 : ℚ) ≤ 12) (sq_nonneg _))).mp he
  have ha : a^2 = 0 := (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  simpa only [ha, zero_add, sub_eq_zero] using sq_eq_zero_iff.mp h₁

theorem cm_three_disc_nonsquare : ¬ IsSquare (3*absDisc) := by decide +kernel

/-- No rational coefficient change yields a cube-root eigenvalue. -/
theorem cm_no_third_root {K : Type*} [Field K] [CharZero K] (π : K)
    (hπ : π^2 - (t : K)*π + (pR : K) = 0) (u v : ℚ) :
    ((u : K) + (v : K)*π)^2 + ((u : K) + (v : K)*π) + 1 ≠ 0 := by
  intro h
  have he : (absDisc : ℚ)*v^2 = 3 := by
    apply radical_constraint (2*π - (t : K)) _ (2*u + (t : ℚ)*v + 1) v
    · unfold absDisc
      push_cast
      linear_combination 4*hπ
    · push_cast
      linear_combination 4*h
  apply cm_three_disc_nonsquare
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(absDisc : ℚ)*v, ?_⟩
  push_cast
  linear_combination -(absDisc : ℚ) * he

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.cm_three_disc_nonsquare
#print axioms CompactDualSpectrum.GridComparison.P256.cm_no_third_root
