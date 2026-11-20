import Drk.Papers.NoFreeParameters.GlobalReturnSelection
import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-!
The explicit dimension-variable intrinsic-return construction has a nonempty
reproductive branch exactly in complex dimension two. Both signs of the
canonical chart kernel are covered. No arbitrary abstract DRK action is
identified with this constructor by this theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConstructedSelection

section DimensionVariable
open GlobalReturnSelection

/-- One exact event of this calculated action already forces dimension two.
The recursive branch is sufficient to supply such an event but is not needed
as a separate premise for this local necessity calculation. -/
-- Review role: MAIN | ConstructedSelection.dimension_two_of_exact_event
theorem dimension_two_of_exact_event (compact : Bool) (m : ℕ)
    {State : Type*} (u v : Coordinate m) (kernelIn : State → Kernel m)
    (extra : State → Prop) (next : State → State) {s t : State}
    (hcarry : (proposal compact m u v kernelIn extra next).properlyCarries
      (proposal compact m u v kernelIn extra next).kernel s)
    (hout : (proposal compact m u v kernelIn extra next).action s =
      some ((proposal compact m u v kernelIn extra next).kernel, t)) : m + 2 = 2 := by
  have hk : kernelIn s = KernelJetCarrier.kernel compact (m + 3) := hcarry.1
  have hret : returnedKernel m u v kernelIn s = KernelJetCarrier.kernel compact (m + 3) :=
    congrArg Prod.fst (Option.some.inj hout)
  have hinv : ∀ z w : Coordinate m,
      KernelJetCarrier.kernel compact (m + 3)
        ((CommutatorSelection.tangentGenerator u v).mulVec z)
        ((CommutatorSelection.tangentGenerator u v).mulVec w) =
          KernelJetCarrier.kernel compact (m + 3) z w := by
    intro z w
    simpa only [returnedKernel, hk] using congrFun (congrFun hret z) w
  have hunit := KernelReturnRigidity.unitary_of_kernel_return compact (m + 3) (by omega)
    (CommutatorSelection.tangentGenerator u v) hinv
  have hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = -1 := by
    calc
      _ = -((CommutatorSelection.tangentGenerator u v).conjTranspose *
          CommutatorSelection.tangentGenerator u v) := by
        simp only [KernelJetGenerator.tangentGenerator_skew, neg_mul, neg_neg]
      _ = -1 := by rw [hunit]
  exact QuadraticCommutatorSelection.dimension_two u v (-1) (by norm_num)
    (by simpa using hquad)

/-- Complete existence-and-necessity statement for the specified constructor.
The surviving branch is the already implemented whole-state CH2/CP2 successor,
including its carried kernel, full frame, and indexed section content. -/
-- Review role: MAIN | ConstructedSelection.reproductive_branch_iff_dimension_two
theorem reproductive_branch_iff_dimension_two (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : Coordinate m) (kernelIn : State → Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (proposal compact m u v kernelIn extra next).AdmittedDomain),
        D.ReproductiveBranch) ↔ m + 2 = 2 := by
  constructor
  · rintro ⟨State, u, v, kernelIn, extra, next, D, B⟩
    obtain ⟨s, hs⟩ := B.nonempty
    obtain ⟨t, ht⟩ := B.continues hs
    exact dimension_two_of_exact_event compact m u v kernelIn extra next (D.carries hs) ht.2.1
  · intro hm
    have hm0 : m = 0 := by omega
    subst m
    let ν : GlobalReturnSuccessor.Vec := ![1, 0]
    have hν : ∑ i, Complex.normSq (ν i) = 1 := by
      norm_num [ν, Fin.sum_univ_two]
    obtain ⟨D, B⟩ := ch2_branch compact Unit 1 ν (by norm_num) hν
    exact ⟨GlobalReturnSuccessor.State compact Unit, ν, CarriedAnchorFrame.companion 1 ν,
      GlobalReturnSuccessor.State.kernelIn, GlobalReturnSuccessor.ValidFrame,
      GlobalReturnSuccessor.step compact Unit 1 ν, D, B⟩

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
      ((GlobalReturnSelection.proposal compact 0 s.direction
        (CarriedAnchorFrame.companion s.phase s.direction)
        State.kernelIn ValidFrame (step compact Index s.phase s.direction)).successor^[r]) s := by
  rw [GlobalReturnSelection.ch2_proposal]
  exact glued_orbit_eq_fixed compact Index s.phase s.direction hs.2.1 hs.2.2
    (own_sector compact Index hs) r

end ImplementedSuccessor

end Drk.FPL.ConstructedSelection
