import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
The explicit modular scattering quotient Λ(2s-1)/Λ(2s), where Λ is the completed
Riemann zeta function. Its meromorphy and reflection law follow from general
zeta-function foundations. Identification as the modular Eisenstein constant-term
coefficient is proved in EisensteinConstantTerm. Its spectral interpretation and
scattering for general groups remain open.
Pointwise inverse identities include nonvanishing conditions: Lean's totalized
division at a zero or pole is not a meromorphic functional equation there.
-/

noncomputable section

namespace SelbergZeta

def modularScattering (s : ℂ) : ℂ :=
  completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

/-- The equivalent normalization used for the constant term of the modular Eisenstein series. -/
theorem modularScattering_eq_reflected_quotient (s : ℂ) :
    modularScattering s = completedRiemannZeta (2 - 2 * s) / completedRiemannZeta (2 * s) := by
  have heq : 2 - 2 * s = 1 - (2 * s - 1) := by ring
  rw [heq, completedRiemannZeta_one_sub]
  rfl

theorem meromorphic_completedZeta : Meromorphic completedRiemannZeta := by
  intro s
  have h0 : MeromorphicAt completedRiemannZeta₀ s :=
    (differentiable_completedZeta₀.analyticAt s).meromorphicAt
  have heq : completedRiemannZeta =
      fun z : ℂ ↦ completedRiemannZeta₀ z - 1 / z - 1 / (1 - z) :=
    funext completedRiemannZeta_eq
  rw [heq]
  fun_prop

theorem meromorphic_modularScattering : Meromorphic modularScattering := by
  intro s
  have hnum := (meromorphic_completedZeta (2 * s - 1)).comp_analyticAt
    (g := fun z : ℂ ↦ 2 * z - 1) (x := s)
    (show AnalyticAt ℂ (fun z : ℂ ↦ 2 * z - 1) s by fun_prop)
  have hden := (meromorphic_completedZeta (2 * s)).comp_analyticAt
    (g := fun z : ℂ ↦ 2 * z) (x := s)
    (show AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) s by fun_prop)
  exact hnum.div hden

/-- Reflection interchanges the numerator and denominator, even with totalized values. -/
theorem modularScattering_reflection (s : ℂ) :
    modularScattering (1 - s) = (modularScattering s)⁻¹ := by
  unfold modularScattering
  have h1 : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
  have h2 : 2 * (1 - s) = 1 - (2 * s - 1) := by ring
  rw [h1, h2, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub, inv_div]

/-- The multiplicative functional equation at regular nonzero values. -/
theorem modularScattering_mul_reflection (s : ℂ)
    (hn : completedRiemannZeta (2 * s - 1) ≠ 0)
    (hd : completedRiemannZeta (2 * s) ≠ 0) :
    modularScattering s * modularScattering (1 - s) = 1 := by
  rw [modularScattering_reflection]
  exact mul_inv_cancel₀ (div_ne_zero hn hd)

/-- Holomorphy wherever both completed-zeta arguments are regular and the denominator is nonzero. -/
theorem differentiableAt_modularScattering (s : ℂ)
    (h0 : 2 * s ≠ 0) (h1 : 2 * s ≠ 1) (h2 : 2 * s ≠ 2)
    (hd : completedRiemannZeta (2 * s) ≠ 0) :
    DifferentiableAt ℂ modularScattering s := by
  have hn0 : 2 * s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hn1 : 2 * s - 1 ≠ 1 := by intro h; apply h2; linear_combination h
  exact ((differentiableAt_completedZeta hn0 hn1).comp s (by fun_prop)).div
    ((differentiableAt_completedZeta h0 h1).comp s (by fun_prop)) hd

theorem completedZeta_ne_zero_right_halfPlane {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re] at hs
    linarith
  intro h
  apply riemannZeta_ne_zero_of_one_lt_re hs
  rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]

/-- In the convergence half-plane no extra regularity or nonvanishing is assumed. -/
theorem modularScattering_regular_right_halfPlane {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ modularScattering s ∧ modularScattering s ≠ 0 ∧
      modularScattering s * modularScattering (1 - s) = 1 := by
  have hnum : 1 < (2 * s - 1).re := by
    norm_num [Complex.sub_re, Complex.mul_re]
    linarith
  have hden : 1 < (2 * s).re := by
    norm_num [Complex.mul_re]
    linarith
  have h0 : 2 * s ≠ 0 := by intro h; simp only [h, Complex.zero_re] at hden; linarith
  have h1 : 2 * s ≠ 1 := by intro h; simp only [h, Complex.one_re] at hden; linarith
  have h2 : 2 * s ≠ 2 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.mul_re] at hr
    linarith
  have hn := completedZeta_ne_zero_right_halfPlane hnum
  have hd := completedZeta_ne_zero_right_halfPlane hden
  exact ⟨differentiableAt_modularScattering s h0 h1 h2 hd,
    div_ne_zero hn hd, modularScattering_mul_reflection s hn hd⟩

end SelbergZeta
