import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

noncomputable section
open Drk.FPL Drk.FPL.ReproductiveSpecificationSymmetry
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open GeneratedSectionPresentations RecursivePhaseWitness

#print axioms output_unique
#print axioms specification_transport
#print axioms actual_output_satisfies
#print axioms specification_iff_actual_output
#print axioms exact_return_and_admission
#print axioms recursive_specification
#print axioms successor_covariant_of_specification
#print axioms output_fixed_of_specification
#print axioms history_covariant_of_specification
#print axioms presentation_satisfies_specification
#print axioms presentation_values_transport
#print axioms specification_iff_presentation_limit

-- The complete symmetric packet is fixed only when its anchor AND carried
-- determinant are fixed. Then the same symmetry fixes the entire output.
example (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0]) :
    transportOutput U (value (phaseSeed compact δ)
      (Classical.choice ((presentations compact Unit).nonempty (phaseSeed compact δ)))) =
      value (phaseSeed compact δ)
        (Classical.choice ((presentations compact Unit).nonempty (phaseSeed compact δ))) := by
  apply output_fixed_of_specification U hU
  · apply presentation_satisfies_specification
    exact PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
      (fun _ => (1 / 2 : ℂ))
  · simpa only [hdet, one_mul] using transportState_phaseSeed compact U hU hanchor δ

-- Every allowed input expansion transports to an allowed expansion, and the
-- full pair-valued evaluation transports with it. No hcalc is supplied.
example {compact : Bool} {Index : Type*} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (p : Presentation s) :
    value _ (transportPresentation U s p) = transportOutput U (value s p) :=
  presentation_values_transport U hU hs p (transportPresentation U s p)
