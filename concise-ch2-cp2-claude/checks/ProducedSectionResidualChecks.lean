import Drk.Papers.NoFreeParameters.ProducedSectionResidual

noncomputable section
open Matrix Drk.FPL Drk.FPL.ProducedSectionResidual
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.KernelMixedResponse
open Drk.FPL.KernelJetCarrier

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

#print axioms commutator_remainder
#print axioms orthogonal_pair_residual_zero
#print axioms sharedReturn_residual_zero
#print axioms actual_section_response_residual_zero
#print axioms admitted_residual_zero
#print axioms recursive_residual_zero
#print axioms actual_determinant_character_one

-- The actual derivative supplier discharges the representation argument.
-- This produces a matrix and Z = 0 together, without an assumed response law.
example (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ v z : Vec, HasDerivAt (fun t : ℝ =>
        (((proposal compact Unit δ ν).successor
          (ActualSuccessorJets.kernelSectionState compact δ ν (t • v))).content () : Section) z)
        (jet 3 (R.mulVec v) z) 0) ∧
      diagonalResidual (dyad ν ν) R = 0 ∧
      IntrinsicDeterminantLine.signedCharacter compact R 1 = 1 := by
  refine ⟨sharedReturn δ ν, ActualSuccessorJets.successor_kernelSection_derivative compact δ ν,
    ?_, actual_determinant_character_one compact δ ν hδ hν⟩
  exact actual_section_response_residual_zero compact δ ν hν _
    (ActualSuccessorJets.successor_kernelSection_derivative compact δ ν)

-- At every produced state the existing branch supplies renewed admission;
-- the same one-step matrix is used, with that state's carried direction.
example (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) (k : ℕ) :
    let next := ((proposal compact Index δ ν).successor^[k]) s
    stateGenerator next = sharedReturn δ ν ∧
      diagonalResidual (dyad next.direction next.direction) (sharedReturn δ ν) = 0 := by
  exact ⟨(recursive_kernel_and_generator compact Index δ ν hδ hν hs k).2,
    recursive_residual_zero compact Index δ ν hδ hν hs k⟩

-- A scalar block is invisible to projector motion and is NOT zero in general.
-- This also prevents conflating Z(Q) with Z(Q²) for a quarter return.
example :
    diagonalResidual (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) (-1) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalResidual, Matrix.mul_apply, Fin.sum_univ_two]
