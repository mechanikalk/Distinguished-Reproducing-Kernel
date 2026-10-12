import Drk.Papers.NoFreeParameters.ActualGeneratedCarrier

open Drk.FPL KernelJetCarrier CommutatorSelection ActualGeneratedCarrier Filter Topology

#print axioms kernel_return_of_actual_output
#print axioms unitary_of_actual_output
#print axioms quadratic_of_actual_output
#print axioms pair_span_eq_top_of_actual_output
#print axioms pair_span_eq_top_of_admitted_state
#print axioms pair_span_eq_top_of_reproductive_branch
#print axioms homogeneous_eq_top_of_actual_output
#print axioms homogeneous_eq_top_of_admitted_state
#print axioms homogeneous_eq_top_of_reproductive_branch
#print axioms dimension_le_two_of_admitted_state
#print axioms dimension_two_of_admitted_state_of_trace
#print axioms dimension_two_of_admitted_state_of_euler_determinant
#print axioms dimension_two_of_admitted_state_of_independent_pair

/-- Admission itself supplies a prior actual event, even without an assumed
nonempty forward reproductive branch. The candidate dimension is arbitrary. -/
example (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : State} (hs : D.admitted s) :
    (Submodule.span ℂ (Set.range ![u, v]) = ⊤) ∧
      homogeneousPairCarrier u v = ⊤ :=
  ⟨pair_span_eq_top_of_admitted_state compact m u v kernelIn extra next D hs,
    homogeneous_eq_top_of_admitted_state compact m u v kernelIn extra next D hs⟩

/-- Arbitrary ambient candidate dimension and whole-state update: the actual
carried event exhausts the finite carrier without a dimension-two premise. -/
example (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State) {s t : State}
    (hcarry : kernelIn s = kernel compact (m + 1))
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).action s =
      some (kernel compact (m + 1), t)) :
    (Submodule.span ℂ (Set.range ![u, v]) = ⊤) ∧
      homogeneousPairCarrier u v = ⊤ :=
  ⟨pair_span_eq_top_of_actual_output compact m u v kernelIn extra next hcarry hout,
    homogeneous_eq_top_of_actual_output compact m u v kernelIn extra next hcarry hout⟩

/-- Integration with the already existing actual admitted branch. This
regression is a Fin 2 specialization of the dimension-variable theorem above. -/
example (compact : Bool) (Index : Type*) (δ : ℂ)
    (ν : GlobalReturnSuccessor.Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    Submodule.span ℂ (Set.range ![ν, CarriedAnchorFrame.companion δ ν]) = ⊤ := by
  obtain ⟨D, B⟩ := GlobalReturnSelection.ch2_branch compact Index δ ν hδ hν
  exact pair_span_eq_top_of_reproductive_branch compact 2 ν
    (CarriedAnchorFrame.companion δ ν) GlobalReturnSuccessor.State.kernelIn
    GlobalReturnSuccessor.ValidFrame (GlobalReturnSuccessor.step compact Index δ ν) D B

/-- Carrier exhaustion includes the distinguished homogeneous line. -/
example (compact : Bool) (Index : Type*) (δ : ℂ)
    (ν : GlobalReturnSuccessor.Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    homogeneousPairCarrier ν (CarriedAnchorFrame.companion δ ν) = ⊤ := by
  obtain ⟨D, B⟩ := GlobalReturnSelection.ch2_branch compact Index δ ν hδ hν
  exact homogeneous_eq_top_of_reproductive_branch compact 2 ν
    (CarriedAnchorFrame.companion δ ν) GlobalReturnSuccessor.State.kernelIn
    GlobalReturnSuccessor.ValidFrame (GlobalReturnSuccessor.step compact Index δ ν) D B

/- The lower cases are checked on the same arbitrary-dimension construction.
Neither endpoint gets a dimension-two coordinate type or supplied quadratic. -/
section LowerDimensions
variable (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : State} (hs : D.admitted s)

example (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) : m = 2 :=
  dimension_two_of_admitted_state_of_trace compact m u v kernelIn extra next D hs hu htrace

example (hu : ∑ i, Complex.normSq (u i) = 1)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      ((Real.cos t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) +
        (Real.sin t : ℂ) • tangentGenerator u v).det = 1) : m = 2 :=
  dimension_two_of_admitted_state_of_euler_determinant
    compact m u v kernelIn extra next D hs hu hdet

example (hpair : LinearIndependent ℂ ![u, v]) : m = 2 :=
  dimension_two_of_admitted_state_of_independent_pair compact m u v kernelIn extra next D hs hpair

example (hm : 2 < m) : False := by
  have hle := dimension_le_two_of_admitted_state compact m u v kernelIn extra next D hs
  omega
end LowerDimensions

-- The empty geometric carrier cannot contain the required unit anchor.
example (u : Fin 0 → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1) : False := by
  have hpos := QuadraticCommutatorSelection.dimension_pos_of_unit_anchor u hu
  omega
