import SelbergZeta.ModularScattering
import Mathlib.Analysis.Meromorphic.Order

/-! On the left half of the critical strip the explicit scattering coefficient
has a pole at half of each zeta zero, with the same multiplicity. The reflected
numerator is evaluated in the region of absolute convergence. -/

noncomputable section
open Complex Filter Set
open scoped Topology

namespace SelbergZeta

/-- The gamma factor preserves the order of the ordinary zeta function in
positive real part. -/
theorem completedZeta_order_eq_zeta_of_re_pos {ρ : ℂ} (hρ : 0 < ρ.re) :
    meromorphicOrderAt completedRiemannZeta ρ = meromorphicOrderAt riemannZeta ρ := by
  have hγ : AnalyticAt ℂ (fun z : ℂ ↦ (Gammaℝ z)⁻¹) ρ :=
    differentiable_Gammaℝ_inv.analyticAt ρ
  have he : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (Gammaℝ z)⁻¹) * completedRiemannZeta := by
    have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρ
    filter_upwards [(eventually_ne_nhds hρ0).filter_mono nhdsWithin_le_nhds] with z hz
    rw [riemannZeta_def_of_ne_zero hz, Pi.mul_apply, div_eq_mul_inv, mul_comm]
  exact ((meromorphicOrderAt_congr he).trans
    (meromorphicOrderAt_mul_of_ne_zero hγ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hρ)))).symm

/-- The meromorphic order of completed zeta is finite everywhere, by
continuation from the regular nonzero value at two. -/
theorem completedZeta_order_ne_top (ρ : ℂ) :
    meromorphicOrderAt completedRiemannZeta ρ ≠ ⊤ := by
  have h₂ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (meromorphic_completedZeta 2)).mp
    ⟨_, completedZeta_ne_zero_right_halfPlane (s := 2) (by norm_num),
      (differentiableAt_completedZeta (s := 2) (by norm_num) (by norm_num)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds⟩
  exact (meromorphic_completedZeta.meromorphicOn (s := univ)).meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ ρ) (by rw [h₂]; exact WithTop.zero_ne_top)

/-- In the open critical strip the reflected numerator is a unit at `ρ / 2`.
Dilation by two preserves the zero multiplicity in the denominator. -/
theorem modularScattering_order_half_strip (ρ : ℂ) (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    meromorphicOrderAt modularScattering (ρ / 2) = -meromorphicOrderAt riemannZeta ρ := by
  let n := fun z : ℂ ↦ completedRiemannZeta (2 - 2 * z)
  let d := fun z : ℂ ↦ completedRiemannZeta (2 * z)
  have h2 : 2 * (ρ / 2) = ρ := by ring
  have hre : 1 < (2 - ρ).re := by simp [Complex.sub_re]; linarith
  have ha : 2 - ρ ≠ 0 := by intro h; rw [h] at hre; norm_num at hre
  have hb : 2 - ρ ≠ 1 := by intro h; rw [h] at hre; norm_num at hre
  have hann : AnalyticAt ℂ completedRiemannZeta (2 - 2 * (ρ / 2)) := by
    rw [h2]
    exact (meromorphic_completedZeta _).analyticAt (differentiableAt_completedZeta ha hb).continuousAt
  have hn : AnalyticAt ℂ n (ρ / 2) := hann.comp (f := fun z : ℂ ↦ 2 - 2 * z) (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 2 - 2 * z) (ρ / 2))
  have hnv : n (ρ / 2) ≠ 0 := by simpa only [n, h2] using completedZeta_ne_zero_right_halfPlane hre
  have hn0 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hn.meromorphicAt).mp
    ⟨_, hnv, hn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hA : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) (ρ / 2) := by fun_prop
  have hD : deriv (fun z : ℂ ↦ 2 * z) (ρ / 2) ≠ 0 := by
    have h := (hasDerivAt_id (ρ / 2)).const_mul (2 : ℂ)
    change deriv (fun z : ℂ ↦ 2 * id z) (ρ / 2) ≠ 0
    rw [h.deriv]
    norm_num
  have hd : MeromorphicAt d (ρ / 2) := (meromorphic_completedZeta _).comp_analyticAt hA
  have hd0 : meromorphicOrderAt d (ρ / 2) = meromorphicOrderAt completedRiemannZeta ρ :=
    (meromorphicOrderAt_comp_of_deriv_ne_zero (f := completedRiemannZeta) hA hD).trans (by rw [h2])
  have he : modularScattering = n / d := funext modularScattering_eq_reflected_quotient
  rw [he, meromorphicOrderAt_div hn.meromorphicAt hd, hn0, hd0, zero_sub,
    completedZeta_order_eq_zeta_of_re_pos hlo]

/-- A pole of the scalar at `ρ/2` is equivalent to an actual zero of ζ at `ρ`
throughout the open critical strip. This direction and its converse use no RH. -/
theorem modularScattering_pole_half_iff (ρ : ℂ) (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    meromorphicOrderAt modularScattering (ρ / 2) < 0 ↔ riemannZeta ρ = 0 := by
  rw [modularScattering_order_half_strip ρ hlo hhi]
  have hfin : meromorphicOrderAt riemannZeta ρ ≠ ⊤ := by
    rw [← completedZeta_order_eq_zeta_of_re_pos hlo]
    exact completedZeta_order_ne_top ρ
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hreg : ρ ≠ 1 := by rintro rfl; simp at hhi
  have hc : Tendsto riemannZeta (𝓝[≠] ρ) (𝓝 (riemannZeta ρ)) :=
    (differentiableAt_riemannZeta hreg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hM : MeromorphicAt riemannZeta ρ := by
    have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hlo
    apply ((meromorphic_completedZeta ρ).mul (differentiable_Gammaℝ_inv.analyticAt ρ).meromorphicAt).congr
    filter_upwards [(eventually_ne_nhds hρ0).filter_mono nhdsWithin_le_nhds] with z hz
    rw [Pi.mul_apply, riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]
  have hsign : -meromorphicOrderAt riemannZeta ρ < 0 ↔ 0 < meromorphicOrderAt riemannZeta ρ := by
    rw [← hk]
    change ((-k : ℤ) : WithTop ℤ) < (0 : ℤ) ↔ ((0 : ℤ) : WithTop ℤ) < (k : WithTop ℤ)
    simp only [WithTop.coe_lt_coe, neg_lt_zero]
  rw [hsign, ← tendsto_zero_iff_meromorphicOrderAt_pos hM]
  exact ⟨fun h ↦ tendsto_nhds_unique hc h, fun h ↦ h ▸ hc⟩

end SelbergZeta
