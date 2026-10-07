import SelbergZeta.CanonicalDivisor
import SelbergZeta.SpectralParameter

/-!
Pullback of the entire canonical product along s ↦ s(1-s). Reflection,
zero locations and multiplicities (including the ramification at 1/2) are proved.
The coefficients are supplied, not obtained from an automorphic Laplacian.
There is no identification with Selberg's Euler product in this module.
-/

noncomputable section

namespace SelbergZeta

variable {I : Type*}

def spectralProduct (a : I → ℂ) (s : ℂ) : ℂ := canonicalProduct a (s * (1 - s))

theorem differentiable_spectralProduct (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) : Differentiable ℂ (spectralProduct a) :=
  (differentiable_canonicalProduct a ha).comp (by fun_prop)

theorem spectralProduct_reflection (a : I → ℂ) (s : ℂ) :
    spectralProduct a (1 - s) = spectralProduct a s := by
  simp only [spectralProduct, spectral_parameter_reflection]

theorem spectralProduct_eq_zero_iff (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (s : ℂ) :
    spectralProduct a s = 0 ↔ ∃ i, a i * (s * (1 - s)) = 1 :=
  canonicalProduct_eq_zero_iff a ha _

/-- The spectral coordinate has simple fibers except for the double fiber at 1/2. -/
theorem spectral_parameter_analyticOrderAt (s : ℂ) :
    analyticOrderAt (fun w : ℂ ↦ w * (1 - w) - s * (1 - s)) s =
      if s = 1 / 2 then 2 else 1 := by
  by_cases hs : s = 1 / 2
  · subst s
    rw [if_pos rfl]
    have heq : (fun w : ℂ ↦ w * (1 - w) - 1 / 2 * (1 - 1 / 2)) =
        -((fun w : ℂ ↦ w - 1 / 2) ^ 2) := by ext w; simp only [Pi.neg_apply, Pi.pow_apply]; ring
    have hl : AnalyticAt ℂ (fun w : ℂ ↦ w - 1 / 2) (1 / 2) := by fun_prop
    have hd := (hasDerivAt_id (1 / 2 : ℂ)).sub_const (1 / 2)
    have ho := hl.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (sub_self _) (hd.deriv.trans_ne one_ne_zero)
    rw [heq, analyticOrderAt_neg, analyticOrderAt_pow hl, ho]
    norm_num
  · rw [if_neg hs]
    have hd : HasDerivAt (fun w : ℂ ↦ w * (1 - w)) (1 - 2 * s) s := by
      convert (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1) using 1
      simp only [id_eq]
      ring
    have hn : 1 - 2 * s ≠ 0 := by
      intro h
      apply hs
      linear_combination -h / 2
    have hp : AnalyticAt ℂ (fun w : ℂ ↦ w * (1 - w)) s := by fun_prop
    exact hp.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv.trans_ne hn)

/-- The full divisor of the constructed spectral product, with the central double zeros. -/
theorem spectralProduct_analyticOrderAt (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (s : ℂ) :
    analyticOrderAt (spectralProduct a) s =
      {i | a i * (s * (1 - s)) = 1}.encard * (if s = 1 / 2 then 2 else 1) := by
  change analyticOrderAt (canonicalProduct a ∘ (fun w : ℂ ↦ w * (1 - w))) s = _
  rw [((differentiable_canonicalProduct a ha).analyticAt _).analyticOrderAt_comp
    (by fun_prop), canonicalProduct_analyticOrderAt a ha,
    spectral_parameter_analyticOrderAt]

/-- For a supplied positive real spectrum, every zero has the expected spectral location. -/
theorem spectralProduct_zero_location (eigenvalue : I → ℝ)
    (hpos : ∀ i, 0 < eigenvalue i)
    (hsum : Summable fun i ↦ ‖(eigenvalue i : ℂ)⁻¹‖ ^ 2)
    {s : ℂ} (hz : spectralProduct (fun i ↦ (eigenvalue i : ℂ)⁻¹) s = 0) :
    s.re = 1 / 2 ∨ (s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1) := by
  obtain ⟨i, hi⟩ := (spectralProduct_eq_zero_iff _ hsum s).mp hz
  have hn : (eigenvalue i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i).ne'
  exact spectral_parameter_location (hpos i).le ((inv_mul_eq_one₀ hn).mp hi).symm

end SelbergZeta
