import Drk.Papers.NoFreeParameters.QuaternionicKernelLiftAudit

/-!
A scalar readout can carry the quarter multiplier i on a complex unitary
carrier whose determinant remains one. For the quaternionic matrix pair,
the second transport does not descend through that scalar readout at all.

This distinguishes a quarter-weight calculation from either a determinant
identification or preservation of the scalar readout fibers. The readout
below is a coordinate projection, not an identification with the actual
reproductive decoded phase. This is not a full H/O datum realization.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ScalarQuarterWeightAudit

open Matrix QuaternionicKernelLiftAudit

/-- A surjective complex-linear readout on the full two-coordinate carrier. -/
-- Review role: SUPPORT | ScalarQuarterWeightAudit.coordinateReadout
def coordinateReadout : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Review role: SUPPORT | ScalarQuarterWeightAudit.readout_surjective
theorem readout_surjective : Function.Surjective coordinateReadout := by
  intro a
  exact ⟨![a, 0], rfl⟩

/-- The quarter weight holds on every vector, not just a selected orbit. -/
-- Review role: MAIN | ScalarQuarterWeightAudit.readout_quarter
theorem readout_quarter (z : Fin 2 → ℂ) :
    coordinateReadout ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) =
      Complex.I * coordinateReadout z := by
  simp [coordinateReadout, iTransport, dotProduct, Fin.sum_univ_two]

-- Review role: BRIDGE | ScalarQuarterWeightAudit.readout_j
theorem readout_j (z : Fin 2 → ℂ) :
    coordinateReadout ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) = z 1 := by
  simp [coordinateReadout, jTransport, dotProduct, Fin.sum_univ_two]

-- Review role: SUPPORT | ScalarQuarterWeightAudit.readout_anchor
theorem readout_anchor : coordinateReadout ![1, 0] = 1 := rfl

/-- The zero vector and the second coordinate lie in the same readout fiber,
but their j-transports do not. -/
-- Review role: MAIN | ScalarQuarterWeightAudit.j_fiber_failure
theorem j_fiber_failure :
    coordinateReadout ![0, 1] = coordinateReadout 0 ∧
      coordinateReadout ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![0, 1]) ≠
        coordinateReadout ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec 0) := by
  constructor
  · rfl
  · simp [readout_j]

/-- Even an arbitrary scalar function cannot encode the j-action through
this readout. The obstruction precedes linearity of a scalar transport. -/
-- Review role: MAIN | ScalarQuarterWeightAudit.no_j_readout_factor
theorem no_j_readout_factor :
    ¬ ∃ f : ℂ → ℂ, ∀ z : Fin 2 → ℂ,
      coordinateReadout ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) =
        f (coordinateReadout z) := by
  rintro ⟨f, hf⟩
  apply j_fiber_failure.2
  rw [hf, hf, j_fiber_failure.1]

-- Review role: BRIDGE | ScalarQuarterWeightAudit.no_j_scalar_weight
theorem no_j_scalar_weight :
    ¬ ∃ b : ℂ, ∀ z : Fin 2 → ℂ,
      coordinateReadout ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) =
        b * coordinateReadout z := by
  rintro ⟨b, hb⟩
  exact no_j_readout_factor ⟨fun a => b * a, hb⟩

/-- The full carrier determinant differs from its scalar readout's quarter
multiplier, despite exact kernel preservation by the carrier transport. -/
-- Review role: DIAGNOSTIC | ScalarQuarterWeightAudit.quarter_weight_not_determinant
theorem quarter_weight_not_determinant :
    (iTransport : Matrix (Fin 2) (Fin 2) ℂ).det ≠ Complex.I := by
  rw [iTransport_det]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

end Drk.FPL.ScalarQuarterWeightAudit
