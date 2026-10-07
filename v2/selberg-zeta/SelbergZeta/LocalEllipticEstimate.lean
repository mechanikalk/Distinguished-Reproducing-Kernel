import SelbergZeta.HyperbolicGreen
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
The Euclidean second-derivative identity underlying local elliptic estimates.
For compactly supported smooth functions, the squared L² norm of the Hessian
equals that of the coordinate Laplacian. This is an estimate on the smooth
core, not yet elliptic regularity for weak solutions on the quotient.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ContDiff

namespace SelbergZeta

theorem coordinateDerivative_commute {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (e d : ℝ × ℝ) :
    coordinateDerivative (coordinateDerivative f e) d =
      coordinateDerivative (coordinateDerivative f d) e := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by
      change (2 : WithTop ℕ∞) ≤ ∞
      exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).differentiable (by norm_num)
  funext p
  change (fderiv ℝ (fun x ↦ fderiv ℝ f x e) p) d =
    (fderiv ℝ (fun x ↦ fderiv ℝ f x d) p) e
  rw [fderiv_clm_apply (hd p) (differentiableAt_const e),
    fderiv_clm_apply (hd p) (differentiableAt_const d)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    simpa using ENat.natCast_le_of_coe_top_le_withTop (N := (∞ : WithTop ℕ∞)) le_rfl 2)).eq d e

theorem coordinateDerivative_smooth {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (e : ℝ × ℝ) : ContDiff ℝ ∞ (coordinateDerivative f e) :=
  coordinateDerivative_contDiff hf (by simp) e

theorem coordinateDerivative_pairing {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport f)
    (e : ℝ × ℝ) :
    (∫ p, star (f p) * coordinateDerivative g e p) =
      - ∫ p, star (coordinateDerivative f e p) * g p := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have hsc : HasCompactSupport (fun p ↦ star (f p)) := hc.comp_left (map_zero (starRingEnd ℂ))
  have hsdc : HasCompactSupport (fun p ↦ star (coordinateDerivative f e p)) :=
    (hc.fderiv_apply ℝ e).comp_left (map_zero (starRingEnd ℂ))
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
    (((coordinateDerivative_smooth hf e).continuous.star.mul hg.continuous).integrable_of_hasCompactSupport
      hsdc.mul_right)
    ((hf.continuous.star.mul (coordinateDerivative_smooth hg e).continuous).integrable_of_hasCompactSupport
      hsc.mul_right)
    ((hf.continuous.star.mul hg.continuous).integrable_of_hasCompactSupport hsc.mul_right)
    (fun p _ ↦ hf.differentiable (by simp) p)
    (fun p _ ↦ hg.differentiable (by simp) p)

/-- Two integrations by parts turn the pure-second-derivative cross term into
the squared mixed derivative. -/
theorem coordinateSecondDerivative_cross {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (e d : ℝ × ℝ) :
    (∫ p, star (coordinateDerivative (coordinateDerivative f e) e p) *
      coordinateDerivative (coordinateDerivative f d) d p) =
      ∫ p, star (coordinateDerivative (coordinateDerivative f e) d p) *
        coordinateDerivative (coordinateDerivative f e) d p := by
  have he := coordinateDerivative_smooth hf e
  have hd := coordinateDerivative_smooth hf d
  have h := coordinateDerivative_pairing he (coordinateDerivative_smooth hd d)
    (hc.fderiv_apply ℝ e) e
  rw [coordinateDerivative_commute hd d e, coordinateDerivative_commute hf d e] at h
  rw [coordinateDerivative_green
    (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hc.fderiv_apply ℝ e) d] at h
  exact neg_injective h.symm

def coordinateHessianDensity (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  star (coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0) p) *
      coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0) p +
    2 * (star (coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1) p) *
      coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1) p) +
    star (coordinateDerivative (coordinateDerivative f (0, 1)) (0, 1) p) *
      coordinateDerivative (coordinateDerivative f (0, 1)) (0, 1) p

/-- Exact second-order elliptic energy identity on the compactly supported
smooth coordinate core. -/
theorem coordinateLaplacian_hessian_identity {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ p, star (coordinateLaplacian f p) * coordinateLaplacian f p) =
      ∫ p, coordinateHessianDensity f p := by
  let A := coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0)
  let B := coordinateDerivative (coordinateDerivative f (0, 1)) (0, 1)
  let C := coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1)
  have hA : ContDiff ℝ ∞ A := coordinateDerivative_smooth (coordinateDerivative_smooth hf _) _
  have hB : ContDiff ℝ ∞ B := coordinateDerivative_smooth (coordinateDerivative_smooth hf _) _
  have hC : ContDiff ℝ ∞ C := coordinateDerivative_smooth (coordinateDerivative_smooth hf _) _
  have cA : HasCompactSupport A := (hc.fderiv_apply ℝ _).fderiv_apply ℝ _
  have cB : HasCompactSupport B := (hc.fderiv_apply ℝ _).fderiv_apply ℝ _
  have cC : HasCompactSupport C := (hc.fderiv_apply ℝ _).fderiv_apply ℝ _
  have hi (a b : ℝ × ℝ → ℂ) (ha : Continuous a) (hb : Continuous b)
      (ca : HasCompactSupport a) : Integrable (fun p ↦ star (a p) * b p) :=
    (ha.star.mul hb).integrable_of_hasCompactSupport
      (ca.comp_left (map_zero (starRingEnd ℂ))).mul_right
  have hAA := hi A A hA.continuous hA.continuous cA
  have hAB := hi A B hA.continuous hB.continuous cA
  have hBA := hi B A hB.continuous hA.continuous cB
  have hBB := hi B B hB.continuous hB.continuous cB
  have hCC := hi C C hC.continuous hC.continuous cC
  have hleft : Integrable (fun p ↦ star (A p) * A p + star (B p) * A p) := hAA.add hBA
  have hright : Integrable (fun p ↦ star (A p) * B p + star (B p) * B p) := hAB.add hBB
  have htarget : Integrable (fun p ↦ star (A p) * A p + 2 * (star (C p) * C p)) :=
    hAA.add (hCC.const_mul 2)
  have hab : (∫ p, star (A p) * B p) = ∫ p, star (C p) * C p :=
    coordinateSecondDerivative_cross hf hc (1, 0) (0, 1)
  have hba : (∫ p, star (B p) * A p) = ∫ p, star (C p) * C p := by
    have h := coordinateSecondDerivative_cross hf hc (0, 1) (1, 0)
    rw [coordinateDerivative_commute hf (0, 1) (1, 0)] at h
    exact h
  change (∫ p, star (A p + B p) * (A p + B p)) =
    ∫ p, star (A p) * A p + 2 * (star (C p) * C p) + star (B p) * B p
  simp only [star_add, add_mul, mul_add]
  rw [integral_add hleft hright, integral_add hAA hBA,
    integral_add hAB hBB, integral_add htarget hBB,
    integral_add hAA (hCC.const_mul 2), integral_const_mul, hab, hba]
  ring

end SelbergZeta
