import Drk.Papers.NoFreeParameters.ScalarQuarterWeightAudit

open Drk.FPL Matrix KernelJetCarrier QuaternionicKernelLiftAudit ScalarQuarterWeightAudit

set_option backward.isDefEq.respectTransparency false

-- One surjective nonzero scalar readout has the exact quarter weight, while
-- its full complex carrier transport has determinant one.
example : Function.Surjective coordinateReadout ∧
    coordinateReadout ![1, 0] = 1 ∧
    (iTransport : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
    (∀ z, coordinateReadout ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) =
      Complex.I * coordinateReadout z) :=
  ⟨readout_surjective, readout_anchor, iTransport_det, readout_quarter⟩

-- The SAME pair has the quaternionic relation and exact signed kernel return.
example (compact : Bool) (p : ℕ) (z w : Fin 2 → ℂ) :
    jTransport * iTransport * jTransport⁻¹ = iTransport⁻¹ ∧
      kernel compact p ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
        ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact p z w ∧
      kernel compact p ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
        ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact p z w :=
  ⟨inverting_relation, exact_kernel_returns compact p z w⟩

-- But the second symmetry has no scalar action through this readout,
-- even allowing a nonlinear scalar function. This is not a DRK model.
example :
    coordinateReadout ![0, 1] = coordinateReadout 0 ∧
      ¬ ∃ f : ℂ → ℂ, ∀ z,
        coordinateReadout ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) =
          f (coordinateReadout z) :=
  ⟨j_fiber_failure.1, no_j_readout_factor⟩

-- Nonvanishing does not repair the missing conjugator-ratio identity.
-- All eight quaternionic translates of x=(1,1) have unit scalar readout.
-- The j-ratio is +1 at x and -1 at Ui x, despite the global quarter law.
-- This tests exactly that finite comparison, not the full DRK datum.
example :
    let x : Fin 2 → ℂ := ![1, 1]
    let Ui := (iTransport : Matrix (Fin 2) (Fin 2) ℂ)
    let Uj := (jTransport : Matrix (Fin 2) (Fin 2) ℂ)
    (∀ y ∈ [x, -x, Ui.mulVec x, -(Ui.mulVec x), Uj.mulVec x,
        -(Uj.mulVec x), Ui.mulVec (Uj.mulVec x), -(Ui.mulVec (Uj.mulVec x))],
      ‖coordinateReadout y‖ = 1) ∧
    (∀ z, coordinateReadout (Ui.mulVec z) = Complex.I * coordinateReadout z) ∧
    coordinateReadout (Uj.mulVec x) / coordinateReadout x = 1 ∧
    coordinateReadout (Uj.mulVec (Ui.mulVec x)) / coordinateReadout (Ui.mulVec x) = -1 := by
  dsimp only
  refine ⟨?_, readout_quarter, ?_, ?_⟩
  · simp [coordinateReadout, iTransport, jTransport, dotProduct, Fin.sum_univ_two]
  · rw [readout_j]
    norm_num [coordinateReadout]
  · rw [readout_j, readout_quarter]
    norm_num [coordinateReadout, iTransport, dotProduct, Fin.sum_univ_two]

#print axioms readout_surjective
#print axioms readout_quarter
#print axioms readout_j
#print axioms readout_anchor
#print axioms j_fiber_failure
#print axioms no_j_readout_factor
#print axioms no_j_scalar_weight
#print axioms quarter_weight_not_determinant
