import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The complex period conic of the rank-19 marked family

After a real basis change the residual quadratic form has signs (+,+,−).
These identities describe a chart of its isotropic conic and the two
Hermitian forms there. Identifying the period lattice of a K3 surface
is a geometric input, independent of these complex algebra calculations.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.K3Conic

open Complex
open scoped ComplexConjugate

abbrev V := ℂ × ℂ × ℂ

def q (v : V) : ℂ := v.1^2 + v.2.1^2 - v.2.2^2

def omega (z : ℂ) : V := (1+z^2, I*(1-z^2), 2*z)

def chart (v : V) : ℂ := v.1 - I*v.2.1

def signed (s : ℂ) (u v : V) : ℂ :=
  u.1 * conj v.1 + u.2.1 * conj v.2.1 + s * u.2.2 * conj v.2.2

theorem period_conic (z : ℂ) : q (omega z) = 0 := by
  change (1+z^2)^2 + (I*(1-z^2))^2 - (2*z)^2 = 0
  rw [mul_pow, I_sq]
  ring

theorem chart_normalized (z : ℂ) : chart (omega z) = 2 := by
  change (1+z^2) - I*(I*(1-z^2)) = 2
  rw [← mul_assoc, I_mul_I]
  ring

theorem omega_ne_zero (z : ℂ) : omega z ≠ 0 := by
  intro hz
  have h := chart_normalized z
  rw [hz] at h
  norm_num [chart] at h

/-- Equality even up to rescaling forces equality of the parameters. -/
theorem projective_injective {z w c : ℂ} (h : omega z = c • omega w) :
    c = 1 ∧ z = w := by
  have hc : chart (c • omega w) = c * chart (omega w) := by
    simp only [chart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [← h, chart_normalized, chart_normalized] at hc
  have h1 : c = 1 := by linear_combination -hc / 2
  rw [h1, one_smul] at h
  have h2 : 2*z = 2*w := congrArg (fun v : V => v.2.2) h
  exact ⟨h1, by linear_combination h2 / 2⟩

private theorem expansion (s z w : ℂ) :
    signed s (omega z) (omega w) =
      2*(1 + 2*s*z*conj w + (z*conj w)^2) := by
  simp only [signed, omega, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
    conj_I]
  linear_combination -(1-z^2)*(1-(conj w)^2) * I_sq

theorem plus_kernel (z w : ℂ) :
    signed 1 (omega z) (omega w) = 2*(1 + z*conj w)^2 := by
  rw [expansion]
  ring

theorem minus_kernel (z w : ℂ) :
    signed (-1) (omega z) (omega w) = 2*(1 - z*conj w)^2 := by
  rw [expansion]
  ring

theorem minus_diagonal (z : ℂ) :
    signed (-1) (omega z) (omega z) = ((2*(1-‖z‖^2)^2 : ℝ) : ℂ) := by
  rw [minus_kernel, mul_conj, normSq_eq_norm_sq]
  push_cast
  rfl

theorem disk_positive {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (signed (-1) (omega z) (omega z)).re := by
  rw [minus_diagonal, ofReal_re]
  have hs : 0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  exact mul_pos (by norm_num) (pow_pos hs _)

theorem boundary_null {z : ℂ} (hz : ‖z‖ = 1) :
    signed (-1) (omega z) (omega z) = 0 := by
  rw [minus_diagonal, hz]
  norm_num

end CompactDualSpectrum.GridComparison.P256.K3Conic

#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.period_conic
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.omega_ne_zero
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.projective_injective
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.plus_kernel
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.minus_kernel
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.minus_diagonal
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.disk_positive
#print axioms CompactDualSpectrum.GridComparison.P256.K3Conic.boundary_null
