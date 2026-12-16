import Drk.Papers.NoFreeParameters.ActualPhaseResponseLine

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open PhaseSectionCalculation RecursivePhaseWitness ActualPhaseResponseLine

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

#print axioms responseVector
#print axioms responseLine
#print axioms response_hasDerivAt
#print axioms response_nonzero_and_rank_one
#print axioms responseVector_covariant
#print axioms responseLine_covariant
#print axioms responseLine_invariant_of_fixed_input

/-- The retained half-axis kernel section has the computed nonzero response;
the check applies to both signs of the maintained kernel. -/
example (compact : Bool) : responseVector (phaseSeed compact 1) = ![0, -Complex.I] := by
  ext i
  fin_cases i <;>
    simp [responseVector, phaseSeed, phaseAxisCandidate, axisCandidate,
      sectionCandidate, CarriedAnchorFrame.companion]

example (compact : Bool) :
    responseVector (phaseSeed compact 1) ≠ 0 ∧
      Module.finrank ℝ (responseLine (phaseSeed compact 1)) = 1 :=
  response_nonzero_and_rank_one
    (phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ)))

/-- This is the derivative of an actual admitted whole-state successor's
direction field, at a seed carrying a genuine nonzero section. -/
example (compact : Bool) :
    HasDerivAt (fun t : ℝ => ((gluedProposal compact Unit).successor
      (phaseCurve compact Unit (phaseSeed compact 1) t)).direction)
      (responseVector (phaseSeed compact 1)) 0 :=
  response_hasDerivAt
    (phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ)))

/-- A nonidentity calculated quarter return transports the complete seed and
its response by the same matrix. No determinant or covariance premise is added. -/
example (compact : Bool) :
    responseVector (transportState compact Unit (sharedReturn 1 ![1, 0])
      (phaseSeed compact 1)) =
      (sharedReturn 1 ![1, 0]).mulVec (responseVector (phaseSeed compact 1)) :=
  responseVector_covariant _
    (sharedReturn_unitary 1 ![1, 0] (by norm_num) (by norm_num [Fin.sum_univ_two]))
    (phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ)))
