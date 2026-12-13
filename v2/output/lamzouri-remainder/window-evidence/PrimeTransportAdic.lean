import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Periods of affine maps on the 3-adic line

Reduction modulo 3 detects torsion in the 3-adic units. Cubic expansion
excludes 3-torsion in the kernel. A geometric sum excludes torsion of
order prime to 3 there. We apply this to the first difference of an
affine orbit.
-/

namespace CompactDualSpectrum.Transport

private theorem principal_cubic {x : ℤ_[3]} (hr : PadicInt.toZMod x = 1)
    (hx : x ^ 3 = 1) : x = 1 := by
  have hd : (x - 1) ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := by
    rw [RingHom.mem_ker, map_sub, hr, map_one, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hd
  change (3 : ℤ_[3]) ∣ x - 1 at hd
  obtain ⟨y, hy⟩ := hd
  have he : x = 1 + 3 * y := by rw [← hy]; ring
  have hne : 1 + 3*y + 3*y^2 ≠ 0 := by
    intro h
    have hz := congrArg PadicInt.toZMod h
    simp only [map_add, map_one, map_mul, map_ofNat, show (3 : ZMod 3) = 0 by decide,
      zero_mul, add_zero, map_zero] at hz
    exact one_ne_zero hz
  have h : (9 : ℤ_[3]) * y * (1 + 3*y + 3*y^2) = 0 := by
    calc
      _ = x^3 - 1 := by rw [he]; ring
      _ = 0 := by rw [hx, sub_self]
  have h0 : y = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)).resolve_left
    (by norm_num)
  rw [he, h0, mul_zero, add_zero]

private theorem principal_torsion {x : ℤ_[3]} (hr : PadicInt.toZMod x = 1)
    {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 3 ∣ n
    · obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_comm, pow_mul] at hx
      have hk : PadicInt.toZMod (x ^ k) = 1 := by rw [map_pow, hr, one_pow]
      exact ih k (by omega) (by omega) (principal_cubic hk hx)
    · have hne : (∑ i ∈ Finset.range n, x ^ i) ≠ 0 := by
        intro he
        have hz := congrArg PadicInt.toZMod he
        have h : (n : ZMod 3) = 0 := by simpa [map_sum, hr] using hz
        exact hd ((ZMod.natCast_eq_zero_iff n 3).mp h)
      have h := geom_sum_mul x n
      rw [hx, sub_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)

/-- The only possible torsion in the multiplicative group of ℚ₃ has order dividing two. -/
theorem adic_torsion_square {u : ℚ_[3]} {n : ℕ} (hn : 0 < n) (hu : u ^ n = 1) :
    u ^ 2 = 1 := by
  have hle : ‖u‖ ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp
    rw [← norm_pow, hu, norm_one]
  let x : ℤ_[3] := ⟨u, hle⟩
  have hx : x ^ n = 1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_pow, PadicInt.coe_one]
    exact hu
  have hred : PadicInt.toZMod x ≠ 0 := by
    intro he
    have h := congrArg PadicInt.toZMod hx
    rw [map_pow, he, zero_pow hn.ne', map_one] at h
    exact zero_ne_one h
  have hs : PadicInt.toZMod (x ^ 2) = 1 := by
    rw [map_pow]
    exact (show ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1 by decide) _ hred
  have he := principal_torsion hs hn (by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow])
  have h := congrArg (fun z : ℤ_[3] => (z : ℚ_[3])) he
  simp only [PadicInt.coe_pow, PadicInt.coe_one] at h
  exact h

/-- Displacement after any number of iterations of an affine map. -/
theorem affine_displacement (u b x : ℚ_[3]) (n : ℕ) :
    (fun y : ℚ_[3] => u*y+b)^[n] x =
      x + (∑ i ∈ Finset.range n, u ^ i) * (u*x+b-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, geom_sum_succ]
    ring

/-- Every periodic point on the 3-adic affine line has period dividing two. -/
theorem affine_period_two (u b x : ℚ_[3]) {n : ℕ} (hn : 0 < n)
    (h : (fun y : ℚ_[3] => u*y+b)^[n] x = x) : u*(u*x+b)+b = x := by
  rw [affine_displacement, add_eq_left] at h
  rcases mul_eq_zero.mp h with hsum | hfix
  · have hu : u ^ n = 1 := by
      have he := geom_sum_mul u n
      rw [hsum, zero_mul] at he
      exact sub_eq_zero.mp he.symm
    have hne : u - 1 ≠ 0 := by
      intro he
      have hz : (n : ℚ_[3]) = 0 := by simpa [sub_eq_zero.mp he] using hsum
      exact hn.ne' (Nat.cast_eq_zero.mp hz)
    have hh : (u+1)*(u-1) = 0 := by
      rw [← sq_sub_sq, adic_torsion_square hn hu, one_pow, sub_self]
    have hu' : u = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_right hne)
    rw [hu']
    ring
  · rw [sub_eq_zero.mp hfix, sub_eq_zero.mp hfix]

#print axioms adic_torsion_square
#print axioms affine_displacement
#print axioms affine_period_two

end CompactDualSpectrum.Transport
