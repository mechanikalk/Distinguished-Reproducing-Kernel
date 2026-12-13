import PrimeDirectHarmonics
import PrimeDirectDiagonal
import Mathlib.LinearAlgebra.Determinant

/-!
# A determinant obstruction for fourth roots of a scalar operator

If T⁴ acts by a primitive fourth root i on a space of dimension d,
then det(T)⁴ = iᵈ. The determinant is a sixteenth root of unity.
When every such root has fourth power one, d is divisible by four.
-/

namespace CompactDualSpectrum.Three

/-- In the union of the odd-period fields, apply the eighth-root
restriction first to r² and then to r. -/
theorem H_sixteen (r : Direct.H) (hr : r^16 = 1) : r^4 = 1 := by
  have reduce (x : Direct.H) (hx : x^8 = 1) : x^4 = 1 := by
    have he : (x : ℂ)^8 = 1 := by exact_mod_cast hx
    have hf := Direct.fourth_of_eighth Direct.H Direct.H_no_two x.property he
    exact_mod_cast hf
  have he : (r^2)^8 = 1 := by rw [← pow_mul]; exact hr
  apply reduce
  have hf := reduce (r^2) he
  rw [← pow_mul] at hf
  exact hf

/-- The determinant forces dimension divisible by four, including in
the zero-dimensional case. -/
theorem det_four_dvd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {i : K} (hi : i^2 = -1) (hne : (2 : K) ≠ 0)
    (hroot : ∀ r : K, r^16 = 1 → r^4 = 1)
    (T : Module.End K V) (hT : ∀ w, (T^4) w = i • w) :
    4 ∣ Module.finrank K V := by
  have hi4 : i^4 = 1 := by
    rw [show 4 = 2*2 by decide, pow_mul, hi]
    simp
  have hi2 : i^2 ≠ 1 := by
    rw [hi]
    intro h
    apply hne
    exact one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.mp h)
  have ho : orderOf i = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hi2 hi4
  have hop : T^4 = i • (1 : Module.End K V) := LinearMap.ext hT
  have hd : (LinearMap.det T)^4 = i ^ Module.finrank K V := by
    rw [← map_pow, hop, LinearMap.det_smul, map_one, mul_one]
  have hr : (LinearMap.det T)^16 = 1 := by
    rw [show 16 = 4*4 by decide, pow_mul, hd, ← pow_mul, Nat.mul_comm, pow_mul, hi4, one_pow]
  have hid : i ^ Module.finrank K V = 1 := hd.symm.trans (hroot _ hr)
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one hid

/-- A nonzero finite-dimensional space with such a fourth root has dimension at least four. -/
theorem det_four {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] {i : K} (hi : i^2 = -1)
    (hne : (2 : K) ≠ 0) (hroot : ∀ r : K, r^16 = 1 → r^4 = 1)
    (T : Module.End K V) (hT : ∀ w, (T^4) w = i • w) :
    4 ≤ Module.finrank K V :=
  Nat.le_of_dvd Module.finrank_pos (det_four_dvd hi hne hroot T hT)

#print axioms H_sixteen
#print axioms det_four_dvd
#print axioms det_four

end CompactDualSpectrum.Three
