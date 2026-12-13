import PrimeFamilyLinear
import PrimeTowerFrobenius
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Exact order of the ratio of two Frobenius roots

The quotient L is specified by L Y = X. A unit entry of X − Y detects
exactly when a scalar annihilates the difference, even over rings with
zero divisors. The coefficient of Frobenius in a power then determines
the order of L over the finite 3-power rings.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

theorem frobenius_ratio_power_iff {K : Type*} [CommRing K]
    (X Y L : Mat K) (hLY : L*Y = X) (hc : Commute L Y) (hu : IsUnit Y)
    (hX : X^2 - (t : Mat K)*X + (pR : Mat K) = 0)
    (hY : Y^2 - (t : Mat K)*Y + (pR : Mat K) = 0)
    (hd : ∃ i j, IsUnit ((X-Y) i j)) (k : ℕ) :
    L^(3^k) = 1 ↔ ((frobPower k).2 : K) = 0 := by
  have eq : L^(3^k) = 1 ↔ X^(3^k) - Y^(3^k) = 0 := by
    rw [sub_eq_zero, ← hLY, hc.mul_pow]
    constructor
    · intro h
      rw [h, one_mul]
    · intro h
      apply (hu.pow (3^k)).mul_right_cancel
      rw [h, one_mul]
  rw [eq, frob_power_ring X hX, frob_power_ring Y hY, add_sub_add_left_eq_sub,
    ← mul_sub, ← zsmul_eq_mul]
  constructor
  · intro h
    obtain ⟨i,j,hu'⟩ := hd
    have he := congrArg (fun A : Mat K => A i j) h
    simp only [Matrix.smul_apply, zsmul_eq_mul, Matrix.zero_apply] at he
    apply hu'.mul_right_cancel
    rw [he, zero_mul]
  · intro h
    ext i j
    rw [Matrix.smul_apply, zsmul_eq_mul, h, zero_mul, Matrix.zero_apply]

theorem frobenius_ratio_order (m : ℕ) (X Y L : Mat (ZMod (3^(m+3))))
    (hLY : L*Y = X) (hc : Commute L Y) (hu : IsUnit Y)
    (hX : X^2 - (t : Mat (ZMod (3^(m+3))))*X + (pR : Mat (ZMod (3^(m+3)))) = 0)
    (hY : Y^2 - (t : Mat (ZMod (3^(m+3))))*Y + (pR : Mat (ZMod (3^(m+3)))) = 0)
    (hd : ∃ i j, IsUnit ((X-Y) i j)) : orderOf L = 3^(m+1) := by
  have hr := frobenius_ratio_power_iff X Y L hLY hc hu hX hY hd
  apply orderOf_eq_prime_pow
  · rw [hr, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    by_cases hm : m = 0
    · subst m
      norm_num [frobPower]
    obtain ⟨c,hc',h3⟩ := (frob_power_factor m (by omega)).2
    rw [hc', show m+3 = m+2+1 by omega, pow_succ]
    intro h
    exact h3 (Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by decide : (3:ℤ) ≠ 0)) h)
  · rw [hr, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    obtain ⟨c,hc',_⟩ := (frob_power_factor (m+1) (by omega)).2
    exact ⟨c,hc'⟩

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.frobenius_ratio_power_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.frobenius_ratio_order
