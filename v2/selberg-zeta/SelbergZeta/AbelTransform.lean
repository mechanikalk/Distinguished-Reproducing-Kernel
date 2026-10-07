import SelbergZeta.HyperbolicOrbital
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
Identification of the real-line orbital transform with Selberg's singular Abel
integral Q(v) = integral_{v}^{infinity} Phi(t)/sqrt(t-v) dt, equation (3.1).
The square substitution and its Jacobian are proved explicitly. This module
does not assert Abel inversion or analytic-strip estimates.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set

namespace SelbergZeta

def abelTransform (Φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ t in Ioi v, (Real.sqrt (t - v))⁻¹ • Φ t

theorem square_shift_image_Ioi (v : ℝ) :
    (fun x : ℝ ↦ v + x ^ 2) '' Ioi 0 = Ioi v := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lt_add_of_pos_right v (sq_pos_of_pos hx)
  · intro ht
    refine ⟨Real.sqrt (t - v), Real.sqrt_pos.2 (sub_pos.2 ht), ?_⟩
    dsimp only
    rw [Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    ring

theorem square_shift_injOn (v : ℝ) : Set.InjOn (fun x : ℝ ↦ v + x ^ 2) (Ioi 0) := by
  intro x hx y hy he
  have heq : x ^ 2 = y ^ 2 := by linarith
  exact (sq_eq_sq₀ hx.le hy.le).mp heq

theorem integral_even_eq_two_Ioi {f : ℝ → ℂ} (hf : Integrable f)
    (he : ∀ x, f (-x) = f x) : (∫ x, f x) = (2 : ℝ) • ∫ x in Ioi 0, f x := by
  have hn : (∫ x in Iic (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f x := by
    simpa only [neg_zero, he] using (integral_comp_neg_Ioi 0 f).symm
  have hs := integral_add_compl measurableSet_Ioi hf (s := Ioi (0 : ℝ))
  rw [compl_Ioi, hn] at hs
  simpa only [two_smul ℝ] using hs.symm

/-- The nonsingular orbital transform equals exactly the Q-transform in (3.1). -/
theorem abelTransform_eq_radialAbel (Φ : ℝ → ℂ) (v : ℝ)
    (hi : Integrable (fun x : ℝ ↦ Φ (v + x ^ 2))) :
    abelTransform Φ v = radialAbel Φ v := by
  have hd (x : ℝ) (_hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun x : ℝ ↦ v + x ^ 2) (2 * x) (Ioi 0) x := by
    simpa using
      (((hasDerivAt_id x).pow 2).const_add v).hasDerivWithinAt (s := Ioi 0)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (square_shift_injOn v) (fun t ↦ (Real.sqrt (t - v))⁻¹ • Φ t)
  rw [square_shift_image_Ioi] at h
  change abelTransform Φ v = _ at h
  calc
    abelTransform Φ v = ∫ x in Ioi (0 : ℝ), (2 : ℝ) • Φ (v + x ^ 2) := by
      rw [h]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      dsimp only
      rw [add_sub_cancel_left, Real.sqrt_sq hx.le, abs_of_pos (mul_pos (by norm_num) hx),
        smul_smul]
      congr 1
      field_simp [ne_of_gt hx]
    _ = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), Φ (v + x ^ 2) := integral_smul _ _
    _ = radialAbel Φ v := (integral_even_eq_two_Ioi hi (fun x ↦ by rw [neg_sq])).symm

end SelbergZeta
