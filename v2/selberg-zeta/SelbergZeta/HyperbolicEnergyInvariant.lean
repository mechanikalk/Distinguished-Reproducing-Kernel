import SelbergZeta.HyperbolicSmoothAction

/-!
The norm of the hyperbolically scaled differential of a smooth automorphic
function is invariant under the actual group action. This is the geometric
estimate needed to control first derivatives in charts across identified sides.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open UpperHalfPlane Set
open scoped ContDiff

namespace SelbergZeta

theorem hyperbolic_smulFDeriv_norm (g : Matrix.GeneralLinearGroup (Fin 2) ℝ)
    (z : ℍ) (v : ℂ) :
    ‖UpperHalfPlane.smulFDeriv g z v‖ = (g • z).im / z.im * ‖v‖ := by
  rw [UpperHalfPlane.smulFDeriv, ContinuousLinearMap.comp_apply]
  change ‖UpperHalfPlane.σ g (v * ((g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2))‖ = _
  rw [UpperHalfPlane.norm_σ]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  field_simp [z.im_ne_zero]

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))

def quotientHyperbolicDifferential
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ) (z : ℍ) : ℂ →L[ℝ] ℂ :=
  z.im • fderiv ℝ (quotientLiftCoordinates q) (z : ℂ)

theorem quotientLiftCoordinates_action_fderiv
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
    (g : Γ) (z : ℍ) :
    fderiv ℝ (quotientLiftCoordinates q) (z : ℂ) =
      (fderiv ℝ (quotientLiftCoordinates q) (g • z : ℍ)).comp
        (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g.1) z) := by
  let a := Matrix.SpecialLinearGroup.mapGL ℝ g.1
  have he : (fun w : ℂ ↦ quotientLiftCoordinates q (a • ofComplex w : ℍ)) =
      quotientLiftCoordinates q := by
    funext w
    change q (Quotient.mk _ (ofComplex (a • ofComplex w : ℍ))) = _
    rw [UpperHalfPlane.ofComplex_apply]
    exact quotient_lift_invariant q g (ofComplex w)
  have hf : DifferentiableAt ℝ (quotientLiftCoordinates q) (a • z : ℍ) :=
    (hq.differentiableOn (by simp) _ (a • z).im_pos).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (a • z).im_pos)
  have hf' : HasFDerivAt (quotientLiftCoordinates q)
      (fderiv ℝ (quotientLiftCoordinates q) (a • z : ℍ)) (a • ofComplex (z : ℂ) : ℍ) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hf.hasFDerivAt
  have hd := hf'.comp (z : ℂ) (UpperHalfPlane.hasStrictFDerivAt_smul a z).hasFDerivAt
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, he] using hd.fderiv

theorem quotientHyperbolicDifferential_norm_le
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
    (g : Γ) (z : ℍ) :
    ‖quotientHyperbolicDifferential Γ q z‖ ≤ ‖quotientHyperbolicDifferential Γ q (g • z)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [quotientHyperbolicDifferential, ContinuousLinearMap.smul_apply,
    quotientLiftCoordinates_action_fderiv Γ q hq g z, ContinuousLinearMap.comp_apply,
    norm_smul, Real.norm_of_nonneg z.im_pos.le]
  calc
    _ ≤ z.im * (‖fderiv ℝ (quotientLiftCoordinates q) (g • z : ℍ)‖ *
        ‖UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g.1) z v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) z.im_pos.le
    _ = ‖quotientHyperbolicDifferential Γ q (g • z)‖ * ‖v‖ := by
      rw [hyperbolic_smulFDeriv_norm, quotientHyperbolicDifferential, norm_smul,
        Real.norm_of_nonneg (g • z).im_pos.le]
      change z.im * (_ * ((g • z).im / z.im * ‖v‖)) = _
      field_simp [z.im_ne_zero]

/-- The actual smooth quotient differential has invariant hyperbolic norm. -/
theorem quotientHyperbolicDifferential_norm_invariant
    (q : Quotient (MulAction.orbitRel Γ ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
    (g : Γ) (z : ℍ) :
    ‖quotientHyperbolicDifferential Γ q (g • z)‖ = ‖quotientHyperbolicDifferential Γ q z‖ := by
  apply le_antisymm
  · simpa only [inv_smul_smul] using quotientHyperbolicDifferential_norm_le Γ q hq g⁻¹ (g • z)
  · exact quotientHyperbolicDifferential_norm_le Γ q hq g z

end SelbergZeta
