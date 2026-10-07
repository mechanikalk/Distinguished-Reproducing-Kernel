import SelbergZeta.SmoothAutomorphicPeriodization
import SelbergZeta.HyperbolicEnergyPairing

/-! Differentiation of periodized compact tests, with local finiteness proved
from proper discontinuity. The support may cross fundamental-domain sides. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane Filter
open scoped ContDiff Topology

namespace SelbergZeta

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [ProperlyDiscontinuousSMul Γ ℍ]

/-- The derivative of the actual periodization is the locally finite sum of
the derivatives of its translates, for arbitrary compact test support. -/
theorem smoothAutomorphicPeriodization_fderiv_tsum
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) (z : ℍ) :
    fderiv ℝ (quotientLiftCoordinates (G := Γ) (smoothAutomorphicPeriodization (G := Γ) f)) (z : ℂ) =
      ∑' g : Γ, (fderiv ℝ f (g • z : ℍ)).comp
        (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g.1) z) := by
  classical
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport f) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hs).mpr hc
  obtain ⟨V, hV, hVn⟩ := exists_compact_mem_nhds z
  have hzV : z ∈ V := mem_of_mem_nhds hVn
  have hfin := finite_disjoint_inter_image (Γ := Γ) hV hK
  have hzero (g : Γ) (hg : g ∉ hfin.toFinset) : (g • z : ℍ).coe ∉ tsupport f := by
    intro h
    apply hg
    exact hfin.mem_toFinset.mpr ⟨g • z, ⟨z, hzV, rfl⟩, h⟩
  have heq : quotientLiftCoordinates (G := Γ) (smoothAutomorphicPeriodization (G := Γ) f) =ᶠ[𝓝 (z : ℂ)]
      fun v ↦ ∑ g ∈ hfin.toFinset, f (g • ofComplex v : ℍ) := by
    have hn : V ∈ 𝓝 (ofComplex (z : ℂ)) := by simpa using hVn
    filter_upwards [(contMDiffAt_ofComplex (n := ∞) z.im_pos).continuousAt hn] with v hv
    change (∑' g : Γ, f (g • ofComplex v : ℍ)) = _
    apply tsum_eq_sum
    intro g hg
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hg
    exact hfin.mem_toFinset.mpr ⟨g • ofComplex v, ⟨ofComplex v, hv, rfl⟩, h⟩
  have hd (g : Γ) : HasFDerivAt (fun v : ℂ ↦ f (g • ofComplex v : ℍ))
      ((fderiv ℝ f (g • z : ℍ)).comp
        (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g.1) z)) (z : ℂ) := by
    have hh := (hf.differentiable (by simp) (g • z : ℍ)).hasFDerivAt
    have hh' : HasFDerivAt f (fderiv ℝ f (g • z : ℍ)) (g • ofComplex (z : ℂ) : ℍ) := by
      simpa only [UpperHalfPlane.ofComplex_apply] using hh
    exact hh'.comp (z : ℂ)
      (UpperHalfPlane.hasStrictFDerivAt_smul (Matrix.SpecialLinearGroup.mapGL ℝ g.1) z).hasFDerivAt
  rw [heq.fderiv_eq]
  rw [(HasFDerivAt.fun_sum (fun g (_ : g ∈ hfin.toFinset) ↦ hd g)).fderiv]
  symm
  apply tsum_eq_sum
  intro g hg
  rw [fderiv_of_notMem_tsupport ℝ (hzero g hg)]
  ext w
  rfl

end SelbergZeta
