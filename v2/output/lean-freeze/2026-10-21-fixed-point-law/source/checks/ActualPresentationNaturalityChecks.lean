import Drk.Papers.NoFreeParameters.ActualPresentationNaturality

noncomputable section
open Drk.FPL Drk.FPL.ActualPresentationNaturality
open GlobalReturnSuccessor IntrinsicPhaseSuccessor GeneratedSectionPresentations
open PhaseSectionCalculation

#print axioms generatorReadout_value
#print axioms stateGenerator_transport
#print axioms evaluated_generator_transport
#print axioms same_state_values_transport
#print axioms same_state_generator_stage
#print axioms phaseAxisCandidate_transport
#print axioms phaseAxisCandidate_fixed
#print axioms phaseAxisCandidate_generator_stage
#print axioms phaseSeed_fixed
#print axioms phaseSeed_generator_stage
#print axioms generatorReadout_orbit
#print axioms recursive_generator_stage

-- Every indexed axial section is retained, and the determinant phase may be
-- non-real. At every future event any two allowed input expansions regenerate
-- the same computed matrix and satisfy the same-family stabilizer identity.
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (k : ℕ)
    (p q : Presentation (((gluedProposal compact Index).successor^[k])
      (phaseAxisCandidate compact Index δ r))) (j : ℕ) :
    generatorReadout ((presentations compact Index).value
        (((gluedProposal compact Index).successor^[k])
          (phaseAxisCandidate compact Index δ r)) p j) = !![0, star δ; -δ, 0] ∧
    generatorReadout ((presentations compact Index).value
        (((gluedProposal compact Index).successor^[k])
          (phaseAxisCandidate compact Index δ r)) p j) =
      U * generatorReadout ((presentations compact Index).value
        (((gluedProposal compact Index).successor^[k])
          (phaseAxisCandidate compact Index δ r)) q j) * U.conjTranspose := by
  have hs := phaseAxisCandidate_admitted compact Index δ hδ r
  have hadm := Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs k
  change GluedAdmitted compact Index (((gluedProposal compact Index).successor^[k])
    (phaseAxisCandidate compact Index δ r)) at hadm
  constructor
  · rw [generatorReadout_value hadm, generatorReadout_orbit hs]
    exact coordinate_phase_return δ
  · exact recursive_generator_stage U hU hs
      (phaseAxisCandidate_fixed compact Index U hU hdet hanchor δ r) k p q j
