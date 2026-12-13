import PrimeJacobianCM

/-!
# A square root on the K3 quotient cannot be a scalar on P-256

In the rotation quotient, the map induced by 1 − R squares to the map
induced by multiplication by −3. These lemmas concern the characteristic
zero rational endomorphism field of E, including all rational denominators.
-/

namespace CompactDualSpectrum.GridComparison.P256

variable {K : Type*} [Field K] [CharZero K]

/-- The same quadratic extension governs the two possible actions. -/
theorem k3_square_iff_third_root (x : K) :
    x^2 = -3 ↔ ((x-1)/2)^2 + (x-1)/2 + 1 = 0 := by
  constructor
  · intro h
    linear_combination (1/4 : K) * h
  · intro h
    linear_combination 4 * h

/-- No element of the rational Frobenius field squares to −3. -/
theorem cm_no_sqrt_neg_three (π : K)
    (hπ : π^2 - (t : K)*π + (pR : K) = 0) (u v : ℚ) :
    ((u : K) + (v : K)*π)^2 ≠ -3 := by
  intro h
  apply cm_no_third_root π hπ ((u-1)/2) (v/2)
  push_cast
  rw [show ((u : K)-1)/2 + ((v : K)/2)*π = ((u : K)+(v : K)*π-1)/2 by ring]
  exact (k3_square_iff_third_root _).mp h

/-- Scaling by a nonzero rational number cannot evade the obstruction.
This covers the square relation of every odd iterate of 1 − R. -/
theorem cm_no_scaled_sqrt_neg_three (π : K)
    (hπ : π^2 - (t : K)*π + (pR : K) = 0) (u v m : ℚ) (hm : m ≠ 0) :
    ((u : K) + (v : K)*π)^2 ≠ -3*(m : K)^2 := by
  intro h
  apply cm_no_sqrt_neg_three π hπ (u/m) (v/m)
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm
  push_cast
  rw [show (u : K)/m + (v : K)/m*π = ((u : K)+(v : K)*π)/m by ring, div_pow, h]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hm')

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.k3_square_iff_third_root
#print axioms CompactDualSpectrum.GridComparison.P256.cm_no_sqrt_neg_three
#print axioms CompactDualSpectrum.GridComparison.P256.cm_no_scaled_sqrt_neg_three
