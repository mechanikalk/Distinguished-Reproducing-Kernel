import Drk.Papers.NoFreeParameters.ConnectedEvaluationFiberTransport
import Drk.Papers.NoFreeParameters.CompactCubicEvaluationCommutant

/-! Whole-RKHS checks of the evaluation-fiber bridge. The examples supply
real isometries and zero-fiber correspondence, never local energy weights or
coherent-section multipliers. No invariant finite section space is required.
The compact endpoint keeps its same-kernel reference restriction explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.ConnectedEvaluationFiberTransport

section
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- Identity transport satisfies the weaker zero-fiber inputs, without any
-- assumption about carrier dimension or an independently prescribed weight.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0) :
    ∀ _t : ℝ, ∀ x y, RKHS.kernel H ((Equiv.refl X) x) ((Equiv.refl X) y) 1 =
      RKHS.kernel H x y 1 := by
  exact exact_kernel_of_evaluation_fibers o hzero hnonreal
    (fun _ : ℝ => LinearIsometryEquiv.refl ℝ H)
    (fun _ => continuous_const) (fun _ => Equiv.refl X)
    (fun _ => rfl) (fun _ _ _ => Iff.rfl) 0 rfl

-- Conjugate-linear behavior at a connected endpoint contradicts the complex
-- scalar law DERIVED from the same metric and evaluation fibers. No quarter
-- weight or phase multiplier has been prescribed.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : ℝ → H ≃ₗᵢ[ℝ] H) (hc : ∀ v, Continuous (fun t => U t v))
    (e : ℝ → X ≃ X)
    (hnull : ∀ t x v, v x = 0 ↔ (U t v) (e t x) = 0)
    (hidentity : U 0 = LinearIsometryEquiv.refl ℝ H)
    (hanti : ∀ c : ℂ, ∀ f, U 1 (c • f) = star c • U 1 f) : False := by
  have hl := complex_linear_of_evaluation_fibers o hzero hnonreal U hc e hnull 0 hidentity
  let k := RKHS.kerFun H o 1
  have h := hl 1 Complex.I ((U 1).symm k)
  rw [hanti, LinearIsometryEquiv.apply_symm_apply] at h
  have ho := congrArg (fun f : H => f o) h
  simp only [RKHS.coe_smul, Pi.smul_apply, k, RKHS.kerFun_apply, hzero,
    smul_eq_mul, mul_one] at ho
  have him := congrArg Complex.im ho
  norm_num at him

-- Two actual compact cubic interior probes supply the nonreal pair. Only
-- the final label action on the reference slice is identified; intermediate
-- transports may move its entire finite-dimensional section space.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : ℝ → H ≃ₗᵢ[ℝ] H) (hc : ∀ v, Continuous (fun t => U t v))
    (e : ℝ → X ≃ X) (hfix : ∀ t, e t o = o)
    (hnull : ∀ t x v, v x = 0 ↔ (U t v) (e t x) = 0)
    (hidentity : U 0 = LinearIsometryEquiv.refl ℝ H)
    (slice : (Fin 2 → ℂ) → X)
    (hK : ∀ z w, RKHS.kernel H (slice z) (slice w) 1 =
      Drk.FPL.KernelJetCarrier.kernel true 3 z w)
    (hend : ∀ z, e 1 (slice z) = slice (fun i => star (z i))) : False := by
  let z : Fin 2 → ℂ := ![Complex.I / 2, 0]
  let w : Fin 2 → ℂ := ![1 / 2, 0]
  apply no_conjugating_pair o hzero U hc e hfix hnull 0 hidentity 1 (slice z) (slice w)
  · rw [hK]
    change (Drk.FPL.KernelJetCarrier.kernel true 3
      (![Complex.I / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0]).im ≠ 0
    rw [Drk.FPL.CompactCubicEvaluationCommutant.nonreal_kernel_probe]
    norm_num
  · rw [hend, hend, hK, hK]
    exact Drk.FPL.OctonionicCompactPhaseAudit.compact_kernel_conjugated z w

end

#print axioms complex_linear_of_evaluation_fibers
#print axioms exact_kernel_of_evaluation_fibers
#print axioms no_conjugating_pair
