import Drk.Papers.NoFreeParameters.CompactCubicEventPhaseAudit

/-! The reflection uses the actual complete K3 feature metric. These are
component diagnostics, not a symmetry of the whole reproductive construction. -/

noncomputable section
open Drk.FPL CompactCubicEventPhaseAudit CompactCubicEvaluationAdjoint
open ProducedPhaseFactorization IntrinsicPhaseSuccessor
open scoped InnerProductSpace
local instance : InnerProductSpace ℝ Carrier := InnerProductSpace.rclikeToReal ℂ _

-- The direction was calculated from the actual kernel, not a new pairing.
example : ‖difference‖ ^ 2 = (49/16:ℝ) ∧ difference ≠ 0 := by
  refine ⟨difference_norm_sq, ?_⟩
  intro h
  have hn := difference_norm_sq
  rw [h, norm_zero] at hn
  norm_num at hn

-- Every full real Gram pairing is preserved on all twenty real coordinates.
example (u v : Carrier) :
    inner ℝ (reflection u) (reflection v) = inner ℝ u v ∧
    ‖reflection u‖ = ‖u‖ :=
  ⟨reflection.inner_map_map u v, reflection.norm_map u⟩

-- This fixes the whole actual origin evaluation-adjoint image pointwise.
example (c : ℂ) : reflection (((evaluation 0).restrictScalars ℝ).adjoint c) =
    ((evaluation 0).restrictScalars ℝ).adjoint c := by
  rw [evaluation_real_adjoint]
  exact origin_fiber_fixed c

-- Both input pairs really belong to admitted events, not just formal labels.
example : GluedAdmitted true Unit baseState ∧ GluedAdmitted true Unit secondState :=
  ⟨base_event_data.1, second_event_data.1⟩

-- One and the same phase value has two different transported values.
example : pairPhase (kernelFeature (marker 0)) (kernelFeature (marker 2)) =
      pairPhase (kernelFeature (marker 3)) (kernelFeature (marker 4)) ∧
    pairPhase (reflection (kernelFeature (marker 0))) (reflection (kernelFeature (marker 2))) ≠
      pairPhase (reflection (kernelFeature (marker 3))) (reflection (kernelFeature (marker 4))) := by
  obtain ⟨h0,h1,h2,h3⟩ := event_phase_fiber_failure
  constructor
  · rw [h0,h1]
  · rw [h2,h3]
    norm_num

-- Even an exact involution of this Hilbert carrier need not descend through
-- the phase decoder; this does not assert any whole-state return property.
example (v : Carrier) : reflection (reflection v) = v ∧
    ¬ ∃ a : ℂ → ℂ, ∀ u w : Carrier,
      pairPhase (reflection u) (reflection w) = a (pairPhase u w) := by
  refine ⟨?_, no_scalar_phase_action⟩
  exact Submodule.reflection_reflection _ v

#print axioms difference_norm_sq
#print axioms reflection_markers
#print axioms origin_fiber_fixed
#print axioms base_event_data
#print axioms second_event_data
#print axioms event_phase_fiber_failure
#print axioms no_scalar_phase_action
