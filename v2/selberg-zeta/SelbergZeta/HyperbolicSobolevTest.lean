import SelbergZeta.QuotientSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
Local tests for the hyperbolic Sobolev graph. The factors `y` and `y²` are
chosen so that integration against hyperbolic area becomes ordinary
distributional integration by parts in the complex coordinate plane.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

def hyperbolicSobolevTest (D : Set ℍ) :=
  {φ : ℂ → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ UpperHalfPlane.coe '' D}

theorem hyperbolicSobolevTest_support {D : Set ℍ} (φ : hyperbolicSobolevTest D) :
    tsupport φ.1 ⊆ {w : ℂ | 0 < w.im} := by
  rintro w hw
  obtain ⟨z, _, rfl⟩ := φ.2.2.2 hw
  exact z.im_pos

theorem hyperbolic_pullback_compactSupport {f : ℂ → ℝ}
    (hf : HasCompactSupport f) (hs : tsupport f ⊆ range UpperHalfPlane.coe) :
    HasCompactSupport (fun z : ℍ ↦ f (z : ℂ)) := by
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport f) :=
    (isEmbedding_coe.isInducing.isCompact_preimage_iff hs).mpr hf
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro z hz
  exact subset_tsupport _ hz

theorem hyperbolicTest_memLp {D : Set ℍ} {f : ℂ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ range UpperHalfPlane.coe) :
    MemLp (fun z : ℍ ↦ (f (z : ℂ) : ℂ)) 2 (volume.restrict D) :=
  (Complex.continuous_ofReal.comp (hf.comp continuous_coe)).memLp_of_hasCompactSupport
    ((hyperbolic_pullback_compactSupport hc hs).comp_left Complex.ofReal_zero)

def hyperbolicGradientTestL2 {D : Set ℍ} (φ : hyperbolicSobolevTest D) :
    Lp ℂ 2 (volume.restrict D) :=
  (hyperbolicTest_memLp (Complex.continuous_im.mul φ.2.1.continuous)
    φ.2.2.1.mul_left
    (tsupport_mul_subset_right.trans
      (φ.2.2.2.trans (image_subset_range _ _)))).toLp
        (fun z : ℍ ↦ ((z.im * φ.1 (z : ℂ) : ℝ) : ℂ))

def hyperbolicValueTestL2 {D : Set ℍ} (φ : hyperbolicSobolevTest D) (e : ℂ) :
    Lp ℂ 2 (volume.restrict D) :=
  (hyperbolicTest_memLp
    ((Complex.continuous_im.pow 2).mul
      (((φ.2.1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous))
    (φ.2.2.1.fderiv_apply ℝ e).mul_left
    (tsupport_mul_subset_right.trans
      ((tsupport_fderiv_apply_subset ℝ e).trans
        (φ.2.2.2.trans (image_subset_range _ _))))).toLp
          (fun z : ℍ ↦ ((z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e : ℝ) : ℂ))

theorem hyperbolicGradientTestL2_inner {D : Set ℍ} (φ : hyperbolicSobolevTest D)
    (u : Lp ℂ 2 (volume.restrict D)) :
    inner ℂ (hyperbolicGradientTestL2 φ) u =
      ∫ z in D, (z.im * φ.1 (z : ℂ)) • u z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hcoe : (hyperbolicGradientTestL2 φ) =ᵐ[volume.restrict D]
      fun z : ℍ ↦ ((z.im * φ.1 (z : ℂ) : ℝ) : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [hcoe] with z hz
  rw [hz]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

theorem hyperbolicValueTestL2_inner {D : Set ℍ} (φ : hyperbolicSobolevTest D)
    (e : ℂ) (u : Lp ℂ 2 (volume.restrict D)) :
    inner ℂ (hyperbolicValueTestL2 φ e) u =
      ∫ z in D, (z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e) • u z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hcoe : (hyperbolicValueTestL2 φ e) =ᵐ[volume.restrict D]
      fun z : ℍ ↦ ((z.im ^ 2 * fderiv ℝ φ.1 (z : ℂ) e : ℝ) : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [hcoe] with z hz
  rw [hz]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- The weighted tests separate L² on any open domain of finite hyperbolic
area. No compactness or spectral assumption is used. -/
theorem hyperbolicGradientTestL2_separates {D : Set ℍ} (hD : IsOpen D)
    [IsFiniteMeasure (volume.restrict D)] (u : Lp ℂ 2 (volume.restrict D))
    (hu : ∀ φ : hyperbolicSobolevTest D, inner ℂ (hyperbolicGradientTestL2 φ) u = 0) :
    u = 0 := by
  let μ : Measure ℂ := (volume.restrict D).map UpperHalfPlane.coe
  let U : ℂ → ℂ := fun w ↦ u (UpperHalfPlane.ofComplex w)
  have hU : MemLp U 2 μ := by
    rw [measurableEmbedding_coe.memLp_map_measure_iff]
    simpa [U, Function.comp_def] using Lp.memLp u
  have hloc : LocallyIntegrable (fun w : ℂ ↦ w.im • U w) μ := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact ((hU.locallyIntegrable (by norm_num)).integrableOn_isCompact hK).continuousOn_smul
      Complex.continuous_im.continuousOn hK
  have hΩ : IsOpen (UpperHalfPlane.coe '' D) := isOpenEmbedding_coe.isOpenMap _ hD
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc.locallyIntegrableOn _) (fun φ hφ hc hs ↦ ?_)
  · have hp := ae_of_ae_map measurable_coe.aemeasurable hz
    apply Lp.ext
    filter_upwards [hp, ae_restrict_mem hD.measurableSet,
      Lp.coeFn_zero ℂ 2 (volume.restrict D)] with z hz hzD hzero
    have h := hz ⟨z, hzD, rfl⟩
    have hzU : z.im • u z = 0 := by simpa [U] using h
    exact ((smul_eq_zero.mp hzU).resolve_left z.im_ne_zero).trans hzero.symm
  · have ht := hu ⟨φ, hφ, hc, hs⟩
    rw [hyperbolicGradientTestL2_inner] at ht
    change (∫ w, φ w • (w.im • U w) ∂(volume.restrict D).map UpperHalfPlane.coe) = 0
    rw [measurableEmbedding_coe.integral_map]
    simpa [U, smul_smul, mul_comm, mul_assoc] using ht

end SelbergZeta
