import SelbergZeta.ModularScattering
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Riemann hypothesis and the modular scattering coefficient

In the strip `1/4 < re s < 1/2`, the reflected numerator Λ(2 − 2s) is
nonzero by the Euler product. Thus the denominator alone controls regularity.
Reflection of Λ identifies absence of zeros in the right half of its critical
strip with the full Riemann hypothesis.
-/

namespace SelbergZeta

private theorem completedZeta_ne_zero_of_RH (rh : RiemannHypothesis) {z : ℂ}
    (hlo : 1 / 2 < z.re) (hhi : z.re < 1) : completedRiemannZeta z ≠ 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hlo
  have hz1 : z ≠ 1 := by rintro rfl; norm_num at hhi
  intro h
  have hζ : riemannZeta z = 0 := by rw [riemannZeta_def_of_ne_zero hz0, h, zero_div]
  have htriv : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hlo
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (ne_of_gt hlo) (rh z hζ htriv hz1)

/-- RH makes the modular scattering coefficient holomorphic and nonzero in the
open strip between the resonance line and the symmetry line. -/
theorem modularScattering_regular_of_RH (rh : RiemannHypothesis) {s : ℂ}
    (hlo : 1 / 4 < s.re) (hhi : s.re < 1 / 2) :
    DifferentiableAt ℂ modularScattering s ∧ modularScattering s ≠ 0 := by
  have hdenlo : 1 / 2 < (2 * s).re := by norm_num [Complex.mul_re]; linarith
  have hdenhi : (2 * s).re < 1 := by norm_num [Complex.mul_re]; linarith
  have h0 : 2 * s ≠ 0 := by intro h; rw [h] at hdenlo; norm_num at hdenlo
  have h1 : 2 * s ≠ 1 := by intro h; rw [h] at hdenhi; norm_num at hdenhi
  have h2 : 2 * s ≠ 2 := by intro h; rw [h] at hdenhi; norm_num at hdenhi
  have hd := completedZeta_ne_zero_of_RH rh hdenlo hdenhi
  have hn : 1 < (2 - 2 * s).re := by norm_num [Complex.sub_re, Complex.mul_re]; linarith
  refine ⟨differentiableAt_modularScattering s h0 h1 h2 hd, ?_⟩
  rw [modularScattering_eq_reflected_quotient]
  exact div_ne_zero (completedZeta_ne_zero_right_halfPlane hn) hd

private theorem completedZeta_eq_zero_of_nontrivial {z : ℂ} (hz : riemannZeta z = 0)
    (htriv : ¬ ∃ n : ℕ, z = -2 * (n + 1)) : completedRiemannZeta z = 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
  have hΓ : Complex.Gammaℝ z ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact hz0 (by simpa using hn)
    | succ n => exact htriv ⟨n, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero hz0, div_eq_zero_iff] at hz
  exact hz.resolve_right hΓ

/-- Nonvanishing of the explicit modular scattering coefficient in the open
quarter strip implies RH. At a zero denominator its pointwise value in Lean
is zero. -/
theorem riemannHypothesis_of_modularScattering_ne_zero
    (hn : ∀ s : ℂ, 1 / 4 < s.re → s.re < 1 / 2 → modularScattering s ≠ 0) :
    RiemannHypothesis := by
  have right : ∀ z : ℂ, 1 / 2 < z.re → completedRiemannZeta z ≠ 0 := by
    intro z hlo hz
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hlo
    by_cases hhi : z.re < 1
    · have hhalf : (z / 2).re = z.re / 2 := by simp
      have hden : 2 * (z / 2) = z := by ring
      apply hn (z / 2) (by rw [hhalf]; linarith) (by rw [hhalf]; linarith)
      rw [modularScattering, hden, hz, div_zero]
    · apply riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hhi)
      rw [riemannZeta_def_of_ne_zero hz0, hz, zero_div]
  intro z hz htriv _
  have hΛ := completedZeta_eq_zero_of_nontrivial hz htriv
  rcases lt_trichotomy z.re (1 / 2) with h | h | h
  · have hrefl : 1 / 2 < (1 - z).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    exact False.elim (right (1 - z) hrefl ((completedRiemannZeta_one_sub z).trans hΛ))
  · exact h
  · exact False.elim (right z h hΛ)

/-- RH is equivalent to holomorphy and nonvanishing everywhere in the modular
scattering quarter strip. -/
theorem riemannHypothesis_iff_modularScattering_regular :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 4 < s.re → s.re < 1 / 2 →
      DifferentiableAt ℂ modularScattering s ∧ modularScattering s ≠ 0 :=
  ⟨fun rh _ hlo hhi ↦ modularScattering_regular_of_RH rh hlo hhi,
    fun h ↦ riemannHypothesis_of_modularScattering_ne_zero fun s hlo hhi ↦ (h s hlo hhi).2⟩

end SelbergZeta
