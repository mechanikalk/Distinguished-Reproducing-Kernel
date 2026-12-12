import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport
import Drk.Papers.NoFreeParameters.KernelFiberExactTransport
import Drk.Papers.NoFreeParameters.ConnectedKernelEvaluationTransport

/-!
Connected REAL isometries transporting evaluation zero fibers of the same
scalar RKHS preserve its complex scalar structure. If they fix the normalized
origin, they preserve the literal kernel as well. Local energy covariance,
coherent-section transport and all scalar weights are derived, not supplied.
No finite invariant section carrier or quarter-phase representation is used.

The label type has no complex geometry. The scalar RKHS, its nonreal kernel
value, the actual fiber correspondence and pointwise continuous isometries
remain explicit realization data. Abstract limit uniqueness does not provide
these data for a hypothetical H/O realization.
-/

noncomputable section
namespace Drk.FPL.ConnectedEvaluationFiberTransport

open KernelEvaluationCommutant

variable {H X T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    [TopologicalSpace T] [PreconnectedSpace T]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • c • v
    exact mul_smul _ _ _

private theorem kernel_section_ne_zero (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1) (x : X) :
    RKHS.kerFun H x 1 ≠ 0 := by
  intro hz
  have h := congrArg (fun f : H => f o) hz
  dsimp only at h
  rw [RKHS.kerFun_apply, origin_reverse o hzero, RKHS.coe_zero, Pi.zero_apply] at h
  exact one_ne_zero h

/-- The scalar category follows from the unchanged metric and evaluation
zero fibers, with no prescribed local Gram or phase-multiplier equation. -/
-- Review role: MAIN | ConnectedEvaluationFiberTransport.complex_linear_of_evaluation_fibers
theorem complex_linear_of_evaluation_fibers (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : T → H ≃ₗᵢ[ℝ] H) (hcontinuous : ∀ v, Continuous (fun t => U t v))
    (e : T → X ≃ X)
    (hnull : ∀ t x v, v x = 0 ↔ (U t v) (e t x) = 0)
    (t₀ : T) (hidentity : U t₀ = LinearIsometryEquiv.refl ℝ H) :
    ∀ t, ∀ c : ℂ, ∀ v, U t (c • v) = c • U t v := by
  refine ConnectedKernelEvaluationTransport.complex_linear o hzero hnonreal
    (fun t => (U t).toLinearEquiv) hcontinuous (fun t => e t)
    (fun t => (e t).surjective)
    (fun t x => ‖RKHS.kerFun H x 1‖ ^ 2 / ‖RKHS.kerFun H (e t x) 1‖ ^ 2)
    ?_ ?_ t₀ ?_
  · intro t x
    exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (kernel_section_ne_zero o hzero x)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (kernel_section_ne_zero o hzero (e t x))))
  · intro t x v
    exact EvaluationNullspaceTransport.rkhs_energy_of_fibers (U t) x (e t x)
      (kernel_section_ne_zero o hzero x) (kernel_section_ne_zero o hzero (e t x))
      (hnull t x) v
  · change (U t₀).toLinearEquiv = LinearEquiv.refl ℝ H
    rw [hidentity]
    rfl

/-- At a fixed normalized origin the actual real isometries preserve the
literal scalar kernel. All coherent factors are calculated and cancel. -/
-- Review role: MAIN | ConnectedEvaluationFiberTransport.exact_kernel_of_evaluation_fibers
theorem exact_kernel_of_evaluation_fibers (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : T → H ≃ₗᵢ[ℝ] H) (hcontinuous : ∀ v, Continuous (fun t => U t v))
    (e : T → X ≃ X) (hfix : ∀ t, e t o = o)
    (hnull : ∀ t x v, v x = 0 ↔ (U t v) (e t x) = 0)
    (t₀ : T) (hidentity : U t₀ = LinearIsometryEquiv.refl ℝ H) :
    ∀ t x y, RKHS.kernel H (e t x) (e t y) 1 = RKHS.kernel H x y 1 := by
  have hc := complex_linear_of_evaluation_fibers o hzero hnonreal U hcontinuous
    e hnull t₀ hidentity
  intro t
  exact KernelFiberExactTransport.exact_kernel_of_real_fibers o hzero (U t) (hc t)
    (e t) (hfix t) (fun x v hv => (hnull t x v).mp hv)

/-- One genuinely nonreal pair already rules out a conjugating endpoint.
No compact-cubic formula or finite-dimensional invariant space is required. -/
-- Review role: MAIN | ConnectedEvaluationFiberTransport.no_conjugating_pair
theorem no_conjugating_pair (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : T → H ≃ₗᵢ[ℝ] H) (hcontinuous : ∀ v, Continuous (fun t => U t v))
    (e : T → X ≃ X) (hfix : ∀ t, e t o = o)
    (hnull : ∀ t x v, v x = 0 ↔ (U t v) (e t x) = 0)
    (t₀ : T) (hidentity : U t₀ = LinearIsometryEquiv.refl ℝ H)
    (t : T) (x y : X) (hnonreal : (RKHS.kernel H x y 1).im ≠ 0)
    (hconjugate : RKHS.kernel H (e t x) (e t y) 1 = star (RKHS.kernel H x y 1)) :
    False := by
  have he := exact_kernel_of_evaluation_fibers o hzero ⟨x, y, hnonreal⟩
    U hcontinuous e hfix hnull t₀ hidentity t x y
  have hi := congrArg Complex.im (he.symm.trans hconjugate)
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply hnonreal
  linarith

end Drk.FPL.ConnectedEvaluationFiberTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
