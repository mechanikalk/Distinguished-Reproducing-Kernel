import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! PDF 4.7-4.8. Arithmetic of the stated SU(3) highest-weight Casimir
formula. Identifying this number with the representation Casimir, the kernel
Hessian, and the closed response operator remains separate work. -/
noncomputable section
namespace Particles.ColorCasimir

def casimir (p q : ℕ) : ℝ :=
  ((p : ℝ)^2 + (q : ℝ)^2 + (p : ℝ)*q + 3*p + 3*q) / 3

theorem fundamental_value : casimir 1 0 = 4/3 := by norm_num [casimir]
theorem conjugate_value : casimir 0 1 = 4/3 := by norm_num [casimir]
theorem adjoint_value : casimir 1 1 = 3 := by norm_num [casimir]

theorem nonsinglet_lower_bound (p q : ℕ) (h : p ≠ 0 ∨ q ≠ 0) :
    (4/3 : ℝ) ≤ casimir p q := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpq : (0 : ℝ) ≤ (p : ℝ)*q := mul_nonneg hp hq
  rcases h with h | h
  · have hn : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr h
    have hr : (1 : ℝ) ≤ p := by exact_mod_cast hn
    unfold casimir
    nlinarith [sq_nonneg (q : ℝ), sq_nonneg ((p : ℝ)-1)]
  · have hn : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h
    have hr : (1 : ℝ) ≤ q := by exact_mod_cast hn
    unfold casimir
    nlinarith [sq_nonneg (p : ℝ), sq_nonneg ((q : ℝ)-1)]

theorem intrinsic_threshold (p q : ℕ) (h : p ≠ 0 ∨ q ≠ 0) :
    (1 : ℝ) ≤ (3/4)*casimir p q := by
  have hc := nonsinglet_lower_bound p q h
  linarith

end Particles.ColorCasimir
