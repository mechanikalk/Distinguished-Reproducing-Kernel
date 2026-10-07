import SelbergZeta.HyperbolicSobolevTest

/-!
Local integration by parts in the actual hyperbolic frame, including functions
that are smooth only on the upper half-plane. This is the continuous weak
identity used to prove closability of the quotient gradient.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

theorem complex_test_smul_continuous {φ : ℂ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    (hφ : Continuous φ) (hF : ContinuousOn F U) (hU : IsOpen U)
    (hs : tsupport φ ⊆ U) : Continuous (fun w ↦ φ w • F w) :=
  (hφ.continuousOn.smul hF).continuous_of_tsupport_subset hU
    ((tsupport_smul_subset_left _ _).trans hs)

/-- Integration by parts requires smoothness of the second factor only near
the test support, so no extension across the real axis is assumed. -/
theorem upperHalfPlane_test_integration_by_parts {D : Set ℍ}
    (φ : hyperbolicSobolevTest D) {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im}) (e : ℂ) :
    (∫ w : ℂ, φ.1 w • fderiv ℝ F w e) =
      - ∫ w : ℂ, fderiv ℝ φ.1 w e • F w := by
  have hdφ : Continuous (fun w ↦ fderiv ℝ φ.1 w e) :=
    ((φ.2.1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hsφ := hyperbolicSobolevTest_support φ
  have hsdφ : tsupport (fun w ↦ fderiv ℝ φ.1 w e) ⊆ {w : ℂ | 0 < w.im} :=
    (tsupport_fderiv_apply_subset ℝ e).trans hsφ
  have hdF : ContinuousOn (fun w ↦ fderiv ℝ F w e) {w : ℂ | 0 < w.im} :=
    (hF.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).clm_apply
      continuousOn_const
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((complex_test_smul_continuous hdφ hF.continuousOn isOpen_upperHalfPlaneSet hsdφ).integrable_of_hasCompactSupport
      (φ.2.2.1.fderiv_apply ℝ e).smul_right)
    ((complex_test_smul_continuous φ.2.1.continuous hdF isOpen_upperHalfPlaneSet hsφ).integrable_of_hasCompactSupport
      φ.2.2.1.smul_right)
    ((complex_test_smul_continuous φ.2.1.continuous hF.continuousOn isOpen_upperHalfPlaneSet hsφ).integrable_of_hasCompactSupport
      φ.2.2.1.smul_right)
    (fun w _ ↦ φ.2.1.differentiable (by simp) w)
    (fun w hw ↦ (hF.differentiableOn (by simp) w (hsφ hw)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (hsφ hw)))

/-- The two test factors cancel hyperbolic area exactly. -/
theorem hyperbolic_frame_integration_by_parts {D : Set ℍ} (hD : MeasurableSet D)
    (φ : hyperbolicSobolevTest D) {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im}) (e : ℂ) :
    (∫ z in D, (z.im * φ.1 (z : ℂ)) • (z.im • fderiv ℝ F (z : ℂ) e)) =
      - ∫ z in D, (z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • F (z : ℂ) := by
  have hΩ := measurableEmbedding_coe.measurableSet_image.mpr hD
  have hl : (∫ z in D, (z.im * φ.1 (z : ℂ)) • (z.im • fderiv ℝ F (z : ℂ) e)) =
      ∫ w in UpperHalfPlane.coe '' D, φ.1 w • fderiv ℝ F w e := by
    change (∫ z in D, ((z : ℂ).im * φ.1 (z : ℂ)) •
      ((z : ℂ).im • fderiv ℝ F (z : ℂ) e)) = _
    rw [hyperbolic_setIntegral_coe
      (fun w ↦ (w.im * φ.1 w) • (w.im • fderiv ℝ F w e)) hD]
    apply setIntegral_congr_fun hΩ
    rintro _ ⟨z, _, rfl⟩
    simp only [smul_smul]
    congr 1
    have hy : (z : ℂ).im ≠ 0 := z.im_ne_zero
    field_simp [hy]
  have hr : (∫ z in D, (z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • F (z : ℂ)) =
      ∫ w in UpperHalfPlane.coe '' D, fderiv ℝ φ.1 w e • F w := by
    change (∫ z in D, ((z : ℂ).im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • F (z : ℂ)) = _
    rw [hyperbolic_setIntegral_coe
      (fun w ↦ (w.im ^ 2 * fderiv ℝ φ.1 w e) • F w) hD]
    apply setIntegral_congr_fun hΩ
    rintro _ ⟨z, _, rfl⟩
    simp only [smul_smul]
    congr 1
    have hy : (z : ℂ).im ≠ 0 := z.im_ne_zero
    field_simp [hy]
  rw [hl, hr]
  have hzφ (w : ℂ) (hw : w ∉ UpperHalfPlane.coe '' D) : φ.1 w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hw (φ.2.2.2 h))
  have hzdφ (w : ℂ) (hw : w ∉ UpperHalfPlane.coe '' D) : fderiv ℝ φ.1 w e = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun w ↦ fderiv ℝ φ.1 w e)
      (fun h ↦ hw (φ.2.2.2 ((tsupport_fderiv_apply_subset ℝ e) h)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by rw [hzφ w hw, zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by rw [hzdφ w hw, zero_smul])]
  exact upperHalfPlane_test_integration_by_parts φ hF e

end SelbergZeta
