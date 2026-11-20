import Drk.Papers.NoFreeParameters.ActualPresentationTransport

noncomputable section
open Drk.FPL Drk.FPL.ActualPresentationTransport
open GlobalReturnSuccessor IntrinsicPhaseSuccessor GeneratedSectionPresentations
open ActualSuccessorCovariance ActualPresentationNaturality PhaseSectionCalculation
open scoped Drk.FPL.ActualStateTopology

#print axioms presentationEquiv
#print axioms fixedPresentationEquiv
#print axioms presentationEquiv_coefficients
#print axioms presentationEquiv_inverse_coefficients
#print axioms stateGenerator_intertwines
#print axioms phaseAxisCandidate_reindexed_stage
#print axioms phaseAxisCandidate_realized_readout_fixed

-- Both signs and every indexed section use a genuine equivalence, whose
-- inverse exactly recovers the supplied finite presentation.
example (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (s : State compact Index) (p : Presentation s) :
    (presentationEquiv U hU s).symm (presentationEquiv U hU s p) = p :=
  (presentationEquiv U hU s).symm_apply_apply p

-- The actual proposal supplies Realizes; input fixedness, matrix covariance,
-- and readout continuity are calculated rather than added as premises.
example (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    let s := phaseAxisCandidate compact Index δ r
    let output := (gluedKernel compact Index s, (gluedProposal compact Index).successor s)
    U * generatorReadout output * U.conjTranspose = generatorReadout output := by
  exact phaseAxisCandidate_realized_readout_fixed compact Index
    (gluedProposal compact Index) (presentations_realize compact Index)
    U hU hdet hanchor δ hδ r rfl
