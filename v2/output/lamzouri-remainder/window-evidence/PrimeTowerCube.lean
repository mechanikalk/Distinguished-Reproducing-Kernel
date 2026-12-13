import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Cubing through the congruence filtration at 3

The exact identities hold in any associative ring, including matrices.
They propagate a leading coefficient known modulo 3 without assuming
that the unknown higher digits commute with that coefficient.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

variable {R : Type*} [Ring R]

/-- The two higher terms are divisible by 3^(k+2), even at k = 1. -/
theorem tower_cube (A : R) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : R, (1 + 3^k*A)^3 = 1 + 3^(k+1)*A + 3^(k+2)*B := by
  have h (X : R) : (1+X)^3 = 1 + 3*X + 3*X^2 + X^3 := by noncomm_ring
  have hc : Commute ((3:R)^k) A := (Commute.ofNat_left 3 A).pow_left k
  refine ⟨3^(k-1)*A^2 + 3^(2*(k-1))*A^3, ?_⟩
  rw [h, hc.mul_pow, hc.mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc,
    ← pow_succ', ← pow_succ', mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    show k+2+(k-1) = k*2+1 by omega, show k+2+2*(k-1) = k*3 by omega, add_assoc]

private theorem collect_digits (A B : R) (k : ℕ) :
    1 + 3^k*A + 3^(k+1)*B = 1 + 3^k*(A+3*B) := by
  rw [pow_succ, mul_assoc, add_assoc, ← mul_add]

/-- A lift chosen once at level k+1 supplies every successive leading
coefficient by taking powers of the same element. -/
theorem tower_cube_iterate (A B : R) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ C : R, (1 + 3^k*A + 3^(k+1)*B)^(3^r) =
      1 + 3^(k+r)*A + 3^(k+r+1)*C := by
  induction r with
  | zero => exact ⟨B, by simp⟩
  | succ r ih =>
    obtain ⟨D,hd⟩ := ih
    obtain ⟨C,hc⟩ := tower_cube (A+3*D) (show 1 ≤ k+r by omega)
    refine ⟨D+C, ?_⟩
    rw [pow_succ (3:ℕ) r, pow_mul, hd, collect_digits, hc, ← collect_digits, ← Nat.add_assoc k r 1,
      mul_add, add_assoc]

/-- In matrices modulo 3^(r+2), an arbitrary lift of 1+3A modulo 9
produces exactly 1+3^(r+1)A at the deepest nonzero layer. -/
theorem tower_matrix_power (r : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι (ZMod (3^(r+2)))) :
    (1 + 3*A + 9*B)^(3^r) = 1 + 3^(r+1)*A := by
  have hzero : (3 : Matrix ι ι (ZMod (3^(r+2))))^(r+2) = 0 := by
    have hh : (↑(3^(r+2):ℕ) : Matrix ι ι (ZMod (3^(r+2)))) = 0 := by
      rw [← Matrix.diagonal_natCast, ZMod.natCast_self, Matrix.diagonal_zero]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  obtain ⟨C,hc⟩ := tower_cube_iterate A B (le_refl 1) r
  rw [Nat.add_comm 1 r, hzero, zero_mul, add_zero] at hc
  norm_num at hc
  exact hc

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_cube
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_cube_iterate
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_matrix_power
