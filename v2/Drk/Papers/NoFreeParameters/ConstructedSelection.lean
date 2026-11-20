import Drk.Papers.NoFreeParameters.ActualGeneratedCarrier
import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-!
The intrinsic-return construction is indexed by its actual dimension m.
Among candidates with m ≥ 2 it has a nonempty reproductive branch exactly in
complex dimension two. The upper bound itself includes m=0 and m=1; their
separate exclusions are connected in ActualGeneratedCarrier. Both signs of the
canonical chart kernel are covered. No arbitrary abstract DRK action is
identified with this constructor by this theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConstructedSelection

section DimensionVariable
open GlobalReturnSelection

/-- One exact event bounds the arbitrary ambient dimension. The same actual
kernel return supplies its quadratic; zero and one remain explicit lower cases. -/
-- Review role: MAIN | ConstructedSelection.dimension_le_two_of_exact_event
theorem dimension_le_two_of_exact_event (compact : Bool) (m : ℕ)
    {State : Type*} (u v : Coordinate m) (kernelIn : State → Kernel m)
    (extra : State → Prop) (next : State → State) {s t : State}
    (hcarry : (proposal compact m u v kernelIn extra next).properlyCarries
      (proposal compact m u v kernelIn extra next).kernel s)
    (hout : (proposal compact m u v kernelIn extra next).action s =
      some ((proposal compact m u v kernelIn extra next).kernel, t)) : m ≤ 2 := by
  have hquad := ActualGeneratedCarrier.quadratic_of_actual_output
    compact m u v kernelIn extra next hcarry.1 hout
  simpa using QuadraticCommutatorSelection.dimension_le_two u v (-1) (by norm_num) hquad

/-- Retain the original range-restricted endpoint with its lower bound visible.
The unrestricted carrier theorem above has no such dimension premise. -/
-- Review role: MAIN | ConstructedSelection.dimension_two_of_exact_event
theorem dimension_two_of_exact_event (compact : Bool) (m : ℕ)
    {State : Type*} (u v : Coordinate m) (kernelIn : State → Kernel m)
    (extra : State → Prop) (next : State → State) {s t : State}
    (hcarry : (proposal compact m u v kernelIn extra next).properlyCarries
      (proposal compact m u v kernelIn extra next).kernel s)
    (hout : (proposal compact m u v kernelIn extra next).action s =
      some ((proposal compact m u v kernelIn extra next).kernel, t))
    (hm : 2 ≤ m) : m = 2 :=
  Nat.le_antisymm (dimension_le_two_of_exact_event compact m u v kernelIn extra next hcarry hout) hm

/-- Existence and necessity for the specified constructor on the original
candidate range m ≥ 2, now expressed explicitly.
The surviving branch is the already implemented whole-state CH2/CP2 successor,
including its carried kernel, full frame, and indexed section content. -/
-- Review role: MAIN | ConstructedSelection.reproductive_branch_iff_dimension_two
theorem reproductive_branch_iff_dimension_two (compact : Bool) (m : ℕ) (hm : 2 ≤ m) :
    (∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        D.ReproductiveBranch) ↔ m = 2 := by
  constructor
  · rintro ⟨State, u, v, kernelIn, extra, next, D, B⟩
    obtain ⟨s, hs⟩ := B.nonempty
    obtain ⟨t, ht⟩ := B.continues hs
    exact dimension_two_of_exact_event compact m u v kernelIn extra next (D.carries hs) ht.2.1 hm
  · intro hdim
    subst m
    let ν : GlobalReturnSuccessor.Vec := ![1, 0]
    have hν : ∑ i, Complex.normSq (ν i) = 1 := by
      norm_num [ν, Fin.sum_univ_two]
    obtain ⟨D, B⟩ := ch2_branch compact Unit 1 ν (by norm_num) hν
    exact ⟨GlobalReturnSuccessor.State compact Unit, ν, CarriedAnchorFrame.companion 1 ν,
      GlobalReturnSuccessor.State.kernelIn, GlobalReturnSuccessor.ValidFrame,
      GlobalReturnSuccessor.step compact Unit 1 ν, D, B⟩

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

section ImplementedSuccessor

open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier GeneratedSectionPresentations ActualSuccessorCovariance

/-- Nonempty recursive closure, exact pair return and evaluated-presentation
covariance belong to one implemented construction at every actual event. -/
-- Review role: MAIN | ConstructedSelection.implemented_recursive_evaluation_certificate
theorem implemented_recursive_evaluation_certificate
    (compact : Bool) (Index : Type*)
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)] :
    (gluedDomain compact Index).ReproductiveBranch ∧
      DRK.Analytic.Realizes (presentations compact Index) atTop
        (gluedProposal compact Index) ∧
      ∀ (s : State compact Index), GluedAdmitted compact Index s → ∀ r : ℕ,
        let t := ((gluedProposal compact Index).successor^[r]) s
        GluedAdmitted compact Index t ∧
        (gluedProposal compact Index).action t =
          some (kernel compact 3, ((gluedProposal compact Index).successor^[r + 1]) s) ∧
        ∀ (p : Presentation t) (U : Matrix (Fin 2) (Fin 2) ℂ),
          U.conjTranspose * U = 1 → ∀ (i : Index) (j : ℕ) (z : Vec),
          (((presentations compact Index).value (transportState compact Index U t)
            (transportPresentation U t p) j).2.content i : Section) z =
            (((presentations compact Index).value t p j).2.content i : Section)
              (U.conjTranspose.mulVec z) := by
  refine ⟨glued_branch compact Index, presentations_realize compact Index, ?_⟩
  intro s hs r
  dsimp only
  have ht := DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs r
  refine ⟨ht, ?_, ?_⟩
  · exact DRK.RecursiveResponse.orbit_output (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs r
  · intro p U hU i j z
    exact presentation_covariant U hU ht p i j z


/-- Recomputing the generator from each produced state follows exactly the
same history as the dimension-variable family's fixed sector at the input.
This connects the constructed survivor to the selection theorem above. -/
-- Review role: BRIDGE | ConstructedSelection.implemented_history_eq_selected_sector
theorem implemented_history_eq_selected_sector
    (compact : Bool) (Index : Type*) (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (r : ℕ) :
    ((gluedProposal compact Index).successor^[r]) s =
      ((GlobalReturnSelection.proposal compact 2 s.direction
        (CarriedAnchorFrame.companion s.phase s.direction)
        State.kernelIn ValidFrame (step compact Index s.phase s.direction)).successor^[r]) s := by
  rw [GlobalReturnSelection.ch2_proposal]
  exact glued_orbit_eq_fixed compact Index s.phase s.direction hs.2.1 hs.2.2
    (own_sector compact Index hs) r

end ImplementedSuccessor

end Drk.FPL.ConstructedSelection
