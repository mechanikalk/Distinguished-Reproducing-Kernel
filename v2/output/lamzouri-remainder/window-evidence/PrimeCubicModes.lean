import PrimePeriodFourier

/-!
# The cancellation at a = -3 and the reciprocal cubic

The derivative of the short Weierstrass right-hand side has two special
abscissas. Subtract the constant b before iterating the cubic. This
iteration is the third Dickson polynomial, not elliptic-curve doubling.
-/

namespace CompactDualSpectrum

open Polynomial

theorem short_cubic_derivative {R : Type*} [CommRing R] (b : R) :
    derivative (X^3 - 3 * X + C b : R[X]) = 3 * (X-1) * (X+1) := by
  rw [derivative_add, derivative_sub, derivative_X_pow, derivative_C, derivative_mul, derivative_X]
  simp only [map_natCast, derivative_ofNat, zero_mul, mul_one, zero_add, add_zero]
  norm_num
  ring

def cubicTrace {R : Type*} [CommRing R] (x : R) := x^3 - 3*x

theorem short_cubic_fibre {R : Type*} [CommRing R] (b x t : R) (ht : t^2 = 1) :
    (cubicTrace x + b) - (cubicTrace t + b) = (x - t)^2 * (x + 2*t) := by
  unfold cubicTrace
  linear_combination 3 * (x - t) * ht

/-- The reciprocal substitution reduces the 2-torsion cubic to a quadratic
in the third mode u = z^3. -/
theorem cubicTrace_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    cubicTrace (gaussianPair z) = gaussianPair (z^3) := by
  unfold cubicTrace gaussianPair
  field_simp
  ring

theorem short_cubic_zero_iff {K : Type*} [Field K] (b : K) {z : K} (hz : z ≠ 0) :
    cubicTrace (gaussianPair z) + b = 0 ↔ (z^3)^2 + b*z^3 + 1 = 0 := by
  rw [cubicTrace_pair hz, ← mul_eq_zero_iff_left (pow_ne_zero 3 hz)]
  unfold gaussianPair
  rw [mul_add, mul_add, mul_inv_cancel₀ (pow_ne_zero _ hz)]
  ring_nf

/-- Modular recurrence. Its cost is linear in the number of iterations
in modular multiplications, even though the frequency grows as 3^k. -/
def cubicMode (n x : ℕ) : ℕ → ZMod n
  | 0 => x
  | k+1 => cubicTrace (cubicMode n x k)

theorem cubicMode_pair {K : Type*} [Field K] {p n x : ℕ} [CharP K p] (hpn : p ∣ n)
    {z : K} (hz : z ≠ 0) (hx : gaussianPair z = (x : K)) (k : ℕ) :
    ZMod.castHom hpn K (cubicMode n x k) = gaussianPair (z^(3^k)) := by
  induction k with
  | zero => simp [cubicMode, hx]
  | succ k ih =>
    rw [cubicMode, pow_succ, pow_mul, ← cubicTrace_pair (pow_ne_zero _ hz)]
    simp only [cubicTrace, map_sub, map_pow, map_mul, map_ofNat, ih]

theorem cubicMode_return_iff {K : Type*} [Field K] {p n x : ℕ} [CharP K p] (hpn : p ∣ n)
    {z : K} (hz : z ≠ 0) (hx : gaussianPair z = (x : K)) (k : ℕ) :
    ZMod.castHom hpn K (cubicMode n x k) = 2 ↔ orderOf z ∣ 3^k := by
  rw [cubicMode_pair hpn hz hx, orderOf_dvd_iff_pow_eq_one,
      show (2 : K) = gaussianPair (1 : K) by simp [gaussianPair, one_add_one_eq_two],
      gaussianPair_eq_iff (pow_ne_zero _ hz) one_ne_zero, mul_one, or_self]

/-- Look for different prime factors reaching either critical point
at different times. The factor 3 can be checked separately. -/
def cubicFactor (n x k : ℕ) : ℕ :=
  Nat.gcd n ((cubicMode n x k)^2 - 1).val

theorem cubicFactor_dvd (n x k : ℕ) : cubicFactor n x k ∣ n := Nat.gcd_dvd_left _ _

theorem cubicFactor_iff {n p : ℕ} [NeZero n] (hp : p.Prime) (hpn : p ∣ n) (x k : ℕ) :
    p ∣ cubicFactor n x k ↔
      ZMod.castHom hpn (ZMod p) (cubicMode n x k) = 1 ∨
      ZMod.castHom hpn (ZMod p) (cubicMode n x k) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom hpn (ZMod p)
  have hv (u : ZMod n) : p ∣ u.val ↔ φ u = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← map_natCast φ u.val, ZMod.natCast_zmod_val]
  rw [cubicFactor, Nat.dvd_gcd_iff, and_iff_right hpn, hv, map_sub, map_pow, map_one,
    sub_eq_zero, ← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg, one_pow]

theorem cubicFactor_example : cubicFactor 437 3 1 = 19 ∧ 437 = 19 * 23 := by decide

/-- Both CRT components have the same two-cycle. No amount of additional
tripling from this seed will detect a divisor by the derivative. -/
theorem cubicFactor_misses_77 (k : ℕ) : cubicFactor 77 3 k = 1 := by
  have h : cubicMode 77 3 k = 3 ∨ cubicMode 77 3 k = 18 := by
    induction k with
    | zero => decide
    | succ j ih =>
      rw [cubicMode]
      rcases ih with he | he <;> rw [he] <;> decide
  unfold cubicFactor
  rcases h with he | he <;> rw [he] <;> decide

end CompactDualSpectrum

#print axioms CompactDualSpectrum.short_cubic_derivative
#print axioms CompactDualSpectrum.short_cubic_fibre
#print axioms CompactDualSpectrum.cubicTrace_pair
#print axioms CompactDualSpectrum.short_cubic_zero_iff
#print axioms CompactDualSpectrum.cubicMode_pair
#print axioms CompactDualSpectrum.cubicMode_return_iff
#print axioms CompactDualSpectrum.cubicFactor_dvd
#print axioms CompactDualSpectrum.cubicFactor_iff
#print axioms CompactDualSpectrum.cubicFactor_example
#print axioms CompactDualSpectrum.cubicFactor_misses_77
