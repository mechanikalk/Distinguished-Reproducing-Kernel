import FinitePrimeWindowTail
import Mathlib.Analysis.Complex.Convex

noncomputable section
open Filter Set
open scoped Topology

namespace CompactDualSpectrum

/-- A holomorphic continuation of the weighted dyadic logarithmic derivative
through a Gaussian zero forces the packet multiplier to vanish there.
All multiplicities of the Gaussian product are allowed. -/
theorem gaussian_zero_forbids_dyadic_continuation_of_strip {α : ℝ} {ρ : ℂ}
    (hαρ : α < ρ.re) (hρ1 : ρ.re < 1) (hzero : gaussianWindowZeta ρ = 0)
    {A F : ℂ → ℂ} (hA : Differentiable ℂ A) (hAnz : A ρ ≠ 0)
    (hF : AnalyticOnNhd ℂ F {s : ℂ | α < s.re})
    (hmatch : ∀ s : ℂ, 1 < s.re →
      F s = (2-(2:ℂ)^s)*A s*(-deriv gaussianWindowZeta s / gaussianWindowZeta s)) : False := by
  let v : ℂ := ⟨2, 1⟩
  let V := {s : ℂ | 0 < s.im} ∪ {s : ℂ | s.re < 1}
  let U := {s : ℂ | α < s.re} ∩ V
  have hV1 : (1:ℂ) ∉ V := by simp [V]
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_im).union (isOpen_lt Complex.continuous_re continuous_const)
  have hop : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter hVo
  have hpc : IsPreconnected U := by
    dsimp only [U, V]
    rw [inter_union_distrib_left]
    let w : ℂ := ⟨ρ.re,1⟩
    exact IsPreconnected.union w ⟨hαρ, (one_pos : (0:ℝ)<1)⟩ ⟨hαρ,hρ1⟩
      (((convex_halfSpace_re_gt α).inter (convex_halfSpace_im_gt 0)).isPreconnected)
      (((convex_halfSpace_re_gt α).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hρ : ρ ∈ U := ⟨hαρ, Or.inr hρ1⟩
  have hv2 : 1 < v.re := by change (1:ℝ) < 2; norm_num
  have hv : v ∈ U := ⟨hαρ.trans (hρ1.trans hv2), Or.inl (one_pos : (0:ℝ)<1)⟩
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hgood (s : ℂ) (hs : 1 < s.re) : gaussianWindowZeta s ≠ 0 :=
    mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ)
        (.inr (by rintro rfl; simp at hs)) hs.le)
  have hZ : AnalyticOnNhd ℂ gaussianWindowZeta U := by
    apply DifferentiableOn.analyticOnNhd _ hop
    intro s hs
    have hs1 : s ≠ 1 := fun he ↦ hV1 (he ▸ hs.2)
    exact ((differentiableAt_riemannZeta hs1).mul
      (χ.differentiableAt_LFunction s (.inl hs1))).differentiableWithinAt
  let B : ℂ → ℂ := fun s ↦ -((2-(2:ℂ)^s)*A s)
  have hB : Differentiable ℂ B := by
    dsimp [B]
    fun_prop (disch := norm_num)
  have hmatch' : F * gaussianWindowZeta =ᶠ[𝓝 v] B * deriv gaussianWindowZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hv2] with s hs
    simp only [Pi.mul_apply, B, hmatch s hs]
    rw [mul_assoc, div_mul_cancel₀ _ (hgood s hs), mul_neg, neg_mul]
  have hFU := hF.mono (inter_subset_left (t := V))
  have heq := (hFU.mul hZ).eqOn_of_preconnected_of_eventuallyEq
    (fun s hs ↦ (hB.analyticAt s).mul (hZ s hs).deriv) hpc hv hmatch'
  have eqorder := analyticOrderAt_congr (heq.eventuallyEq_of_mem (hop.mem_nhds hρ))
  change analyticOrderAt (F * gaussianWindowZeta) ρ = analyticOrderAt (B * deriv gaussianWindowZeta) ρ at eqorder
  have hfinite := hZ.analyticOrderAt_ne_top_of_isPreconnected hpc hv hρ
    (((hZ v hv).analyticOrderAt_eq_zero.mpr (hgood v hv2)) ▸ ENat.coe_ne_top 0)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hkpos : k ≠ 0 := by
    rintro rfl
    exact (hZ ρ hρ).analyticOrderAt_ne_zero.mpr hzero hk.symm
  obtain ⟨n, rfl⟩ := Nat.exists_add_one_eq.mpr (Nat.pos_of_ne_zero hkpos)
  have horder : analyticOrderAt gaussianWindowZeta ρ = n + 1 := by simpa using hk.symm
  have hbn : B ρ ≠ 0 := by
    apply neg_ne_zero.mpr (mul_ne_zero _ hAnz)
    apply sub_ne_zero.mpr
    intro he
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hρ1
    have hnorm : ‖(2:ℂ)^ρ‖ = (2:ℝ)^ρ.re :=
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (2:ℝ)) ρ
    rw [← he, Complex.norm_ofNat] at hnorm
    norm_num [← hnorm] at hlt
  rw [analyticOrderAt_mul (hFU ρ hρ) (hZ ρ hρ), analyticOrderAt_mul (hB.analyticAt ρ)
    (hZ ρ hρ).deriv, (hB.analyticAt ρ).analyticOrderAt_eq_zero.mpr hbn, zero_add,
    analyticOrderAt_deriv_of_pos (hZ ρ hρ) horder, horder] at eqorder
  have hle : (n:ℕ∞)+1 ≤ analyticOrderAt F ρ + ((n:ℕ∞)+1) := le_add_self
  rw [eqorder] at hle
  exact (by exact_mod_cast Nat.not_succ_le_self n : ¬ (n:ℕ∞)+1 ≤ n) hle

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussian_zero_forbids_dyadic_continuation_of_strip
