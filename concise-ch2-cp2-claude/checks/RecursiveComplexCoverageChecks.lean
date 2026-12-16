import Drk.Papers.NoFreeParameters.RecursiveComplexCoverage

noncomputable section
open Drk.DRK Drk.FPL Filter Topology Matrix
open RecursiveComplexCoverage GlobalReturnSuccessor IntrinsicPhaseSuccessor
open GeneratedSectionPresentations KernelJetCarrier CommutatorSelection
open scoped ActualStateTopology Matrix.Norms.Operator

#print axioms constructed_recursive_basis_jets
#print axioms actual_decoded_noncollinear_of_unit_trace_branch
#print axioms glued_output_basis_jets
#print axioms actual_output_of_generated_limits
#print axioms maintained_kernel_of_realized_prior
#print axioms realized_recursive_jet_certificate
#print axioms realized_admitted_recursive_certificate
#print axioms specified_history_basis_jets
#print axioms balancedAnchor_unit
#print axioms balanced_is_actual_shared_return
#print axioms actual_generator_is_balanced
#print axioms actual_balanced_tangent_action
#print axioms actual_flow_is_balanced
#print axioms realized_recursive_balanced_certificate

-- Neither output identification nor the jet, trace, and generator formulas
-- are supplied again: the existing presentation supplier proves all of them.
example (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let x := (P.successor^[n]) s
    ActualReturnJetCoverage.BasisJetLaw 2 3 (stateGenerator x)
      (gluedKernel compact Index x) ∧ (stateGenerator x).trace = 0 := by
  have h := realized_recursive_jet_certificate compact Index P hreal hs n
  exact ⟨h.2.1, h.2.2.2.1⟩

-- The identical computed coordinates work throughout the actual history.
example (compact : Bool) (Index : Type*) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (n : ℕ) (t : ℝ) :
    NormedSpace.exp (t • stateGenerator (((gluedProposal compact Index).successor^[n]) s)) =
      balancedCoordinates s * NormedSpace.exp (t • CH2BalancedReturn.balancedGenerator) *
        (balancedCoordinates s).conjTranspose :=
  (realized_recursive_balanced_certificate compact Index (gluedProposal compact Index)
    (presentations_realize compact Index) hs n t).2

-- Lower-bound guard for the dimension-variable constructor itself:
-- a unit anchor plus a raw reproductive branch permits dimension one.
-- Its same-generator trace is nonzero. This is not the complete carried-frame
-- specification, and not a full-datum counterexample. It prevents circular
-- removal of the explicit m≥2 premise from PairReturnTransversality.
example (compact : Bool) :
    ∃ (u v : GlobalReturnSelection.Coordinate 1)
      (D : (GlobalReturnSelection.proposal compact 1 u v
        (fun _ : Unit => kernel compact 2) (fun _ => True) id).AdmittedDomain),
      (∑ i, Complex.normSq (u i) = 1) ∧ D.ReproductiveBranch ∧
        (tangentGenerator u v).trace ≠ 0 := by
  let u : Fin 1 → ℂ := fun _ => 1
  let v : Fin 1 → ℂ := fun _ => -Complex.I / 4
  let P := GlobalReturnSelection.proposal compact 1 u v
    (fun _ : Unit => kernel compact 2) (fun _ => True) id
  have hU : (tangentGenerator u v).conjTranspose * tangentGenerator u v = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [u, v, tangentGenerator, pairBlock, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff]
  have hout (s : Unit) : P.ExactReturn s s := by
    change some (GlobalReturnSelection.returnedKernel 1 u v
      (fun _ : Unit => kernel compact 2) s, s) = some (kernel compact 2, s)
    congr 1
    apply Prod.ext
    · funext z w
      exact KernelSectionTransport.kernel_unitary_invariant compact 2 _ hU z w
    · rfl
  let D : P.AdmittedDomain := {
    admitted := fun _ => True
    wellDefined := fun {s} _ => ⟨(P.kernel, s), hout s⟩
    carries := fun _ => ⟨rfl, trivial⟩
    prior := fun {s} _ => ⟨s, trivial, hout s⟩ }
  refine ⟨u, v, D, ?_, ?_, ?_⟩
  · norm_num [u, Fin.sum_univ_succ]
  · exact ⟨⟨(), trivial⟩, fun {s} _ => ⟨s, trivial, hout s, trivial⟩⟩
  · norm_num [u, v, tangentGenerator, pairBlock, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, Complex.ext_iff]
