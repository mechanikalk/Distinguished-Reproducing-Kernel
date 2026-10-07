import SelbergZeta.SmoothAutomorphicPeriodization

/-! Real smoothness of the actual special-linear action in half-plane coordinates. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open UpperHalfPlane
open scoped ContDiff

namespace SelbergZeta

theorem specialLinear_action_contDiff (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe) {w : ℂ | 0 < w.im} := by
  let a := Matrix.SpecialLinearGroup.mapGL ℝ g
  have ha : 0 < a.det.val := by simp [a]
  have hs := (contMDiff_coe (n := ∞)).comp (contMDiff_smul (n := ∞) ha)
  intro w hw
  have hC : ContDiffAt ℂ ∞ (fun v : ℂ ↦ (a • ofComplex v : ℍ).coe) w :=
    UpperHalfPlane.contMDiffAt_iff.mp (hs ⟨w, hw⟩)
  have hR : ContDiffAt ℝ ∞ (fun v : ℂ ↦ (a • ofComplex v : ℍ).coe) w :=
    hC.restrict_scalars ℝ
  exact hR.contDiffWithinAt

theorem subgroup_action_contDiff (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (g : Γ) :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe) {w : ℂ | 0 < w.im} :=
  specialLinear_action_contDiff g.1

end SelbergZeta
