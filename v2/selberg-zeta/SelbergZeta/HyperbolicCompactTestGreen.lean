import SelbergZeta.PeriodizedEnergyUnfolding
import SelbergZeta.UpperHalfPlaneCutoff

/-! Green's identity for a compact complex test and a function smooth only
inside the upper half-plane, in the coordinates used by the quotient charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff SchwartzMap LineDeriv Laplacian

namespace SelbergZeta

theorem complex_mul_continuous_of_tsupport {φ F : ℂ → ℂ}
    (hφ : Continuous φ) (hF : ContinuousOn F {w : ℂ | 0 < w.im})
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) : Continuous (fun w ↦ φ w * F w) :=
  (hφ.continuousOn.mul hF).continuous_of_tsupport_subset isOpen_upperHalfPlaneSet
    (tsupport_mul_subset_left.trans hs)

/-- Bilinear integration by parts with a complex test; no smooth extension
of the second function across the real axis is needed. -/
theorem upperHalfPlane_complex_integration_by_parts {φ F : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im})
    (hF : ContDiffOn ℝ ∞ F {w : ℂ | 0 < w.im}) (e : ℂ) :
    (∫ w : ℂ, φ w * fderiv ℝ F w e) =
      - ∫ w : ℂ, fderiv ℝ φ w e * F w := by
  have hdφ : Continuous (fun w ↦ fderiv ℝ φ w e) :=
    ((hφ.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hsdφ : tsupport (fun w ↦ fderiv ℝ φ w e) ⊆ {w : ℂ | 0 < w.im} :=
    (tsupport_fderiv_apply_subset ℝ e).trans hs
  have hdF : ContinuousOn (fun w ↦ fderiv ℝ F w e) {w : ℂ | 0 < w.im} :=
    (hF.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).clm_apply continuousOn_const
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ)
    ((complex_mul_continuous_of_tsupport hdφ hF.continuousOn hsdφ).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ e).mul_right)
    ((complex_mul_continuous_of_tsupport hφ.continuous hdF hs).integrable_of_hasCompactSupport hc.mul_right)
    ((complex_mul_continuous_of_tsupport hφ.continuous hF.continuousOn hs).integrable_of_hasCompactSupport hc.mul_right)
    (fun w _ ↦ hφ.differentiable (by simp) w)
    (fun w hw ↦ (hF.differentiableOn (by simp) w (hs hw)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (hs hw)))

theorem upperHalfPlane_density_cancel {F : ℂ → ℂ}
    (hs : Function.support F ⊆ {w : ℂ | 0 < w.im}) :
    (∫ z : ℍ, (z.im : ℂ) ^ 2 * F (z : ℂ)) = ∫ w : ℂ, F w := by
  have h := hyperbolic_setIntegral_coe (fun w : ℂ ↦ (w.im : ℂ) ^ 2 * F w) MeasurableSet.univ
  rw [setIntegral_univ, image_univ, UpperHalfPlane.range_coe] at h
  change (∫ z : ℍ, (z.im : ℂ) ^ 2 * F (z : ℂ)) =
    ∫ w in upperHalfPlaneSet, (w.im ^ 2)⁻¹ • ((w.im : ℂ) ^ 2 * F w) at h
  rw [h]
  have he : (∫ w in upperHalfPlaneSet, (w.im ^ 2)⁻¹ • ((w.im : ℂ) ^ 2 * F w)) =
      ∫ w in upperHalfPlaneSet, F w := by
    apply setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet
    intro w hw
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hy : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw)
    field_simp
  rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  exact Function.notMem_support.mp (fun hf ↦ hw (hs hf))

/-- The unfolded hyperbolic energy is minus the Euclidean distributional
Laplacian pairing. -/
theorem hyperbolicBilinearDensity_green
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) q) {w : ℂ | 0 < w.im})
    (φ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w : ℂ | 0 < w.im}) :
    (∫ z, hyperbolicBilinearDensity Γ q φ z) =
      - ∫ w : ℂ, (Δ φ : 𝓢(ℂ, ℂ)) w * quotientLiftCoordinates (G := Γ) q w := by
  let F := quotientLiftCoordinates (G := Γ) q
  have hφd (e : ℂ) : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ (φ : ℂ → ℂ) w e) :=
    ((φ.smooth ⊤).fderiv_right (by simp)).clm_apply contDiff_const
  have hds (e : ℂ) : tsupport (fun w ↦ fderiv ℝ (φ : ℂ → ℂ) w e) ⊆ {w : ℂ | 0 < w.im} :=
    (tsupport_fderiv_apply_subset ℝ e).trans hs
  have hid (e : ℂ) : Integrable (fun w ↦ fderiv ℝ (φ : ℂ → ℂ) w e * fderiv ℝ F w e) :=
    (complex_mul_continuous_of_tsupport (hφd e).continuous
      ((hq.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).clm_apply continuousOn_const)
      (hds e)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_right
  have hi2 (e : ℂ) : Integrable (fun w ↦ fderiv ℝ (fun v ↦ fderiv ℝ (φ : ℂ → ℂ) v e) w e * F w) :=
    (complex_mul_continuous_of_tsupport
      (((hφd e).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
      hq.continuousOn ((tsupport_fderiv_apply_subset ℝ e).trans (hds e))).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ e).fderiv_apply ℝ e).mul_right
  unfold hyperbolicBilinearDensity
  rw [upperHalfPlane_density_cancel (F := fun w ↦ complexDifferentialPairing (fderiv ℝ F w) (fderiv ℝ (φ : ℂ → ℂ) w)) (by
    intro w hw
    by_contra hn
    have hφ : w ∉ tsupport (φ : ℂ → ℂ) := fun h ↦ hn (hs h)
    apply hw
    dsimp only
    rw [fderiv_of_notMem_tsupport ℝ hφ]
    simp [complexDifferentialPairing])]
  have he (e : ℂ) := upperHalfPlane_complex_integration_by_parts (hφd e)
    (hc.fderiv_apply ℝ e) (hds e) hq e
  simp only [complexDifferentialPairing]
  simp_rw [mul_comm (fderiv ℝ F _ _) _]
  rw [integral_add (hid 1) (hid Complex.I), he 1, he Complex.I]
  rw [SchwartzMap.laplacian_eq_sum Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI,
    SchwartzMap.add_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd (e : ℂ) : (⇑(∂_{e} φ : 𝓢(ℂ, ℂ))) =
      fun w ↦ fderiv ℝ (φ : ℂ → ℂ) w e := by
    funext w
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv e φ w
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd]
  simp_rw [add_mul]
  rw [integral_add (hi2 1) (hi2 Complex.I)]
  ring

end SelbergZeta
