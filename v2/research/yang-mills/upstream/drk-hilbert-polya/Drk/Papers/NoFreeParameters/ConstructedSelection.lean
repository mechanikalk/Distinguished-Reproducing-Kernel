import Drk.Papers.NoFreeParameters.ActualGeneratedCarrier

/-!
Paper extract: the dimension-variable constructor has a unit-anchor,
trace-balanced reproductive branch or admitted state exactly in dimension
two. Retained statements and proofs are unchanged.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConstructedSelection

section DimensionVariable
open GlobalReturnSelection

/-- Selection over every natural dimension using explicit existing geometric
certificates: a unit anchor excludes zero and the same generator's trace
balance excludes one. The backward direction supplies both certificates from
the constructed CH2/CP2 branch. No dimension lower bound is assumed. -/
-- Review role: MAIN | ConstructedSelection.unit_trace_branch_iff_dimension_two
theorem unit_trace_branch_iff_dimension_two (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (CommutatorSelection.tangentGenerator u v).trace = 0 ∧
        D.ReproductiveBranch) ↔ m = 2 := by
  constructor
  · rintro ⟨State, u, v, kernelIn, extra, next, D, hu, htrace, B⟩
    obtain ⟨s, hs⟩ := B.nonempty
    exact ActualGeneratedCarrier.dimension_two_of_admitted_state_of_trace
      compact m u v kernelIn extra next D hs hu htrace
  · intro hdim
    subst m
    let ν : GlobalReturnSuccessor.Vec := ![1, 0]
    have hν : ∑ i, Complex.normSq (ν i) = 1 := by
      norm_num [ν, Fin.sum_univ_two]
    obtain ⟨D, B⟩ := ch2_branch compact Unit 1 ν (by norm_num) hν
    refine ⟨GlobalReturnSuccessor.State compact Unit, ν, CarriedAnchorFrame.companion 1 ν,
      GlobalReturnSuccessor.State.kernelIn, GlobalReturnSuccessor.ValidFrame,
      GlobalReturnSuccessor.step compact Unit 1 ν, D, hν, ?_, B⟩
    rw [CarriedAnchorFrame.tangentGenerator_eq_pairBlock,
      CarriedAnchorFrame.pairBlock_trace]

/-- The datum's prior-production clause already supplies the exact event
used by selection. A nonempty admitted domain, with the same unit anchor
and trace certificate, is therefore possible exactly in dimension two.
No separate forward-continuation premise is needed for this implication. -/
-- Review role: MAIN | ConstructedSelection.unit_trace_admission_iff_dimension_two
theorem unit_trace_admission_iff_dimension_two (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (CommutatorSelection.tangentGenerator u v).trace = 0 ∧
        ∃ s, D.admitted s) ↔ m = 2 := by
  constructor
  · rintro ⟨State, u, v, kernelIn, extra, next, D, hu, htrace, s, hs⟩
    exact ActualGeneratedCarrier.dimension_two_of_admitted_state_of_trace
      compact m u v kernelIn extra next D hs hu htrace
  · intro hdim
    obtain ⟨State, u, v, kernelIn, extra, next, D, hu, htrace, B⟩ :=
      (unit_trace_branch_iff_dimension_two compact m).mpr hdim
    exact ⟨State, u, v, kernelIn, extra, next, D, hu, htrace, B.nonempty⟩

end DimensionVariable

end Drk.FPL.ConstructedSelection
