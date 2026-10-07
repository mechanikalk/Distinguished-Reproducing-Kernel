import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Elementary algebra behind the spectral parameter in section 3, pp. 74-76.
This module proves no assertion identifying zeta zeros with Laplace eigenvalues.
We use the nonnegative Laplacian convention: eigenvalue = s(1-s).
-/

namespace SelbergZeta

theorem spectral_parameter_im (s : ℂ) :
    (s * (1 - s)).im = s.im * (1 - 2 * s.re) := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  ring

theorem spectral_parameter_re (s : ℂ) :
    (s * (1 - s)).re = s.re * (1 - s.re) + s.im ^ 2 := by
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  ring

theorem spectral_parameter_reflection (s : ℂ) :
    (1 - s) * (1 - (1 - s)) = s * (1 - s) := by ring

/-- Real spectral value forces either the critical line or the real axis. -/
theorem spectral_parameter_line_or_real {s : ℂ} {eigenvalue : ℝ}
    (h : s * (1 - s) = (eigenvalue : ℂ)) : s.re = 1 / 2 ∨ s.im = 0 := by
  have hi := congrArg Complex.im h
  rw [spectral_parameter_im, Complex.ofReal_im] at hi
  rcases mul_eq_zero.mp hi with hi | hr
  · exact Or.inr hi
  · exact Or.inl (by linarith)

/-- Nonnegative spectral value restricts real parameters to [0,1]. -/
theorem spectral_parameter_location {s : ℂ} {eigenvalue : ℝ} (heigenvalue : 0 ≤ eigenvalue)
    (h : s * (1 - s) = (eigenvalue : ℂ)) :
    s.re = 1 / 2 ∨ (s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1) := by
  rcases spectral_parameter_line_or_real h with hc | hr
  · exact Or.inl hc
  · right
    have he := congrArg Complex.re h
    rw [spectral_parameter_re, Complex.ofReal_re, hr] at he
    refine ⟨hr, ?_, ?_⟩ <;> nlinarith [sq_nonneg s.re, sq_nonneg (s.re - 1)]

theorem spectral_parameter_critical_line {s : ℂ} {eigenvalue : ℝ} (heigenvalue : 1 / 4 ≤ eigenvalue)
    (h : s * (1 - s) = (eigenvalue : ℂ)) : s.re = 1 / 2 := by
  rcases spectral_parameter_line_or_real h with hc | hr
  · exact hc
  · have he := congrArg Complex.re h
    rw [spectral_parameter_re, Complex.ofReal_re, hr] at he
    nlinarith [sq_nonneg (s.re - 1 / 2)]

theorem spectral_parameter_im_sq {s : ℂ} {eigenvalue : ℝ} (heigenvalue : 1 / 4 ≤ eigenvalue)
    (h : s * (1 - s) = (eigenvalue : ℂ)) : s.im ^ 2 = eigenvalue - 1 / 4 := by
  have he := congrArg Complex.re h
  rw [spectral_parameter_re, Complex.ofReal_re, spectral_parameter_critical_line heigenvalue h] at he
  linarith

end SelbergZeta
