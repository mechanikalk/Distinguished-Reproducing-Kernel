import SelbergZeta.HyperbolicSmoothAction

/-!
Density of the quotient energy inclusion, proved by periodizing compactly
supported smooth tests and applying test-function separation. The action is
properly discontinuous and smooth; the open domain has disjoint translates.
No density or smoothing assertion is supplied as a hypothesis.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ] [ProperlyDiscontinuousSMul G ℍ]

theorem smoothAutomorphicPeriodization_memLp
    (ha : ∀ g : G, ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe)
      {w : ℂ | 0 < w.im})
    {D : Set ℍ} (hD : IsOpen D)
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ UpperHalfPlane.coe '' D) :
    MemLp (smoothAutomorphicPeriodization (G := G) f) 2 (orbitMeasure volume D) := by
  have hsm := smoothAutomorphicPeriodization_contDiff ha hf hc
    (hs.trans (image_subset_range _ _))
  have hqm : Measurable (smoothAutomorphicPeriodization (G := G) f) := by
    apply measurable_from_quotient.mpr
    have hct := hsm.continuousOn.comp_continuous continuous_coe (fun z ↦ z.im_pos)
    simpa [quotientLiftCoordinates, Function.comp_def] using hct.measurable
  rw [orbitMeasure, memLp_map_measure_iff hqm.aestronglyMeasurable
    measurable_quotient_mk''.aemeasurable]
  apply (hyperbolicComplexTest_memLp (D := D) hf.continuous hc
    (hs.trans (image_subset_range _ _))).ae_eq
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  exact (smoothAutomorphicPeriodization_eq hdisj hs hz).symm

omit [ProperlyDiscontinuousSMul G ℍ] in
theorem smoothAutomorphicPeriodization_frame_memLp
    {D : Set ℍ} (hD : IsOpen D)
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ UpperHalfPlane.coe '' D) (e : ℂ) :
    MemLp (quotientFrameDerivative (smoothAutomorphicPeriodization (G := G) f) e)
      2 (volume.restrict D) := by
  have hd : Continuous (fun w : ℂ ↦ fderiv ℝ f w e) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hdc : HasCompactSupport (fun w : ℂ ↦ w.im • fderiv ℝ f w e) :=
    HasCompactSupport.smul_left (f := Complex.im) (hc.fderiv_apply ℝ e)
  have hds : tsupport (fun w : ℂ ↦ w.im • fderiv ℝ f w e) ⊆ range UpperHalfPlane.coe :=
    (tsupport_smul_subset_right Complex.im (fun w ↦ fderiv ℝ f w e)).trans
      ((tsupport_fderiv_apply_subset ℝ e).trans (hs.trans (image_subset_range _ _)))
  have hm : MemLp (fun z : ℍ ↦ z.im • fderiv ℝ f (z : ℂ) e) 2 (volume.restrict D) :=
    hyperbolicComplexTest_memLp (Complex.continuous_im.smul hd) hdc hds
  apply hm.ae_eq
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  simp only [quotientFrameDerivative, smoothAutomorphicPeriodization_fderiv hD hdisj hs hz]

/-- The pullback of a quotient energy value realizes every weighted local
test used in the separation theorem. -/
theorem hyperbolicGradientTestL2_mem_pullback_range
    (ha : ∀ g : G, ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe)
      {w : ℂ | 0 < w.im})
    {D : Set ℍ} (hD : IsOpen D)
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    (φ : hyperbolicSobolevTest D) :
    ∃ u : quotientSobolev (G := G) D,
      automorphicPullback volume D (quotientSobolevInclusion D u) = hyperbolicGradientTestL2 φ := by
  let f : ℂ → ℂ := fun w ↦ ((w.im * φ.1 w : ℝ) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp
    (Complex.imCLM.contDiff.mul φ.2.1)
  have hc : HasCompactSupport f := φ.2.2.1.mul_left.comp_left Complex.ofReal_zero
  have hs : tsupport f ⊆ UpperHalfPlane.coe '' D := by
    exact (tsupport_comp_subset Complex.ofReal_zero _).trans
      (tsupport_mul_subset_right.trans φ.2.2.2)
  let q := smoothAutomorphicPeriodization (G := G) f
  have hq : MemLp q 2 (orbitMeasure volume D) :=
    smoothAutomorphicPeriodization_memLp ha hD hdisj hf hc hs
  have hx := smoothAutomorphicPeriodization_frame_memLp hD hdisj hf hc hs 1
  have hy := smoothAutomorphicPeriodization_frame_memLp hD hdisj hf hc hs Complex.I
  have hsm := smoothAutomorphicPeriodization_contDiff ha hf hc
    (hs.trans (image_subset_range _ _))
  refine ⟨⟨quotientSmoothJet D q hq hx hy, quotientSmoothJet_mem D q hq hx hy hsm⟩, ?_⟩
  change automorphicPullback volume D (hq.toLp q) = hyperbolicGradientTestL2 φ
  apply Lp.ext
  have hqae := (quotient_projection_measurePreserving (G := G) volume D).quasiMeasurePreserving.ae
    hq.coeFn_toLp
  have hφae : hyperbolicGradientTestL2 φ =ᵐ[volume.restrict D]
      fun z : ℍ ↦ f (z : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [automorphicPullback_apply_ae volume D (hq.toLp q), hqae, hφae,
    ae_restrict_mem hD.measurableSet] with z hz hqz hφz hzD
  rw [hz, hqz, hφz]
  exact smoothAutomorphicPeriodization_eq hdisj hs hzD

/-- Dense range of the actual quotient inclusion. The only analytic
hypothesis on the domain is finite area; geometric assumptions are openness,
disjoint translates, and a properly discontinuous smooth action. -/
theorem quotientSobolevInclusion_denseRange
    (ha : ∀ g : G, ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe)
      {w : ℂ | 0 < w.im})
    {D : Set ℍ} (hD : IsOpen D)
    (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    [IsFiniteMeasure (volume.restrict D)] :
    DenseRange (quotientSobolevInclusion (G := G) D) := by
  change Dense ((quotientSobolevInclusion (G := G) D).range :
    Set (Lp ℂ 2 (orbitMeasure (G := G) volume D)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  apply (automorphicPullback volume D).injective
  rw [map_zero]
  apply hyperbolicGradientTestL2_separates hD
  intro φ
  obtain ⟨u, hu⟩ := hyperbolicGradientTestL2_mem_pullback_range ha hD hdisj φ
  rw [← hu, automorphicPullback_inner]
  have hmem : quotientSobolevInclusion D u ∈ (quotientSobolevInclusion (G := G) D).range :=
    ⟨u, rfl⟩
  exact Submodule.inner_right_of_mem_orthogonal hmem hv

omit [ProperlyDiscontinuousSMul G ℍ] [MulAction G ℍ] [Group G] in
/-- Specialization to the actual hyperbolic action: coordinate smoothness is
proved for the group action, so it is no longer an input. -/
theorem hyperbolicQuotientSobolevInclusion_denseRange
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] {D : Set ℍ} (hD : IsOpen D)
    (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    [IsFiniteMeasure (volume.restrict D)] :
    DenseRange (quotientSobolevInclusion (G := Γ) D) :=
  quotientSobolevInclusion_denseRange (subgroup_action_contDiff Γ) hD hdisj

end SelbergZeta
