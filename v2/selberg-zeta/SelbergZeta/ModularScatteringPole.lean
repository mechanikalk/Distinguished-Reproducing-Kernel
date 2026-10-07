import SelbergZeta.ModularScattering
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Meromorphic.Order

/-! The modular scattering coefficient has residue 3/pi at s=1. This concerns
the meromorphic coefficient identified in the Eisenstein constant term, and
does not assume meromorphic continuation of the Eisenstein series itself. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex Filter
open scoped Topology

namespace SelbergZeta

theorem completedZeta_two : completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := by
  have hg : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    norm_num [Gammaℝ_def, Gamma_one, cpow_neg_one]
  have hz := riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
  rw [hg, riemannZeta_two, div_inv_eq_mul] at hz
  apply (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [← hz]
  ring

theorem modularScattering_residue_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * modularScattering s)
      (𝓝[≠] 1) (𝓝 (3 / (Real.pi : ℂ))) := by
  have ht : Tendsto (fun s : ℂ ↦ 2 * s - 1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun s : ℂ ↦ 2 * s - 1) 1 := by fun_prop
      simpa only [mul_one, show (2 : ℂ) - 1 = 1 by norm_num] using
        h.tendsto.mono_left (show 𝓝[≠] (1 : ℂ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 2 * s - 1 ≠ 1
      change s ≠ 1 at hs
      intro h
      apply hs
      linear_combination h / 2
  have hn := completedRiemannZeta_residue_one.comp ht
  have hd : Tendsto (fun s : ℂ ↦ completedRiemannZeta (2 * s))
      (𝓝[≠] 1) (𝓝 (completedRiemannZeta 2)) := by
    have h := (differentiableAt_completedZeta
      (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (2 : ℂ) ≠ 1)).continuousAt
    have ht2 : Tendsto (fun s : ℂ ↦ 2 * s) (𝓝[≠] 1) (𝓝 2) := by
      have h2 : ContinuousAt (fun s : ℂ ↦ 2 * s) 1 := by fun_prop
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
    exact h.tendsto.comp ht2
  have h := (hn.div hd (completedZeta_ne_zero_right_halfPlane
    (by norm_num : 1 < (2 : ℂ).re))).div_const 2
  rw [completedZeta_two] at h
  convert h using 1
  · ext s
    dsimp only [Function.comp_apply, Pi.div_apply, modularScattering]
    ring
  · congr 1
    field_simp
    norm_num

theorem modularScattering_order_one : meromorphicOrderAt modularScattering 1 = -1 := by
  have hid : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 :=
    (show AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 by fun_prop).meromorphicAt
  have hm := hid.mul (meromorphic_modularScattering 1)
  have ho := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hm).mp
    ⟨3 / (Real.pi : ℂ), div_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero), modularScattering_residue_one⟩
  rw [meromorphicOrderAt_mul hid (meromorphic_modularScattering 1),
    meromorphicOrderAt_id_sub_const] at ho
  have htop : meromorphicOrderAt modularScattering 1 ≠ ⊤ := by
    intro h
    simp [h] at ho
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hn] at ho ⊢
  have he : (1 : ℤ) + n = 0 := by exact_mod_cast ho
  have hn1 : n = -1 := by omega
  simp [hn1]

end SelbergZeta
