import Drk.Papers.NoFreeParameters.ActualInputIsotropy

open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.ActualSuccessorCovariance Drk.FPL.RecursivePhaseWitness
open Drk.FPL.ActualInputIsotropy

private def anchorFlip : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private theorem anchorFlip_unitary : anchorFlip.conjTranspose * anchorFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [anchorFlip, Matrix.mul_apply, Fin.sum_univ_two]

-- This genuine anchor-fixing unitary still changes the retained determinant phase.
example : anchorFlip.mulVec (![1, 0] : Vec) = ![1, 0] := by
  ext i
  fin_cases i <;> norm_num [anchorFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example (compact : Bool) :
    transportState compact Unit anchorFlip (phaseSeed compact 1) ≠ phaseSeed compact 1 := by
  intro hfix
  have heq := (phaseSeed_fixed_iff compact 1 (by simp) anchorFlip anchorFlip_unitary).mp hfix
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) heq
  norm_num [anchorFlip] at hentry

-- Identity really fixes the complete input, with arbitrary retained content.
example {compact : Bool} {Index : Type*} (s : State compact Index) :
    transportState compact Index 1 s = s := transportState_one s

-- The same nonidentity anchor stabilizer fails at every admitted recursive event.
example (compact : Bool) (m : ℕ) :
    transportState compact Unit anchorFlip
        (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact 1)) ≠
      ((gluedProposal compact Unit).successor^[m]) (phaseSeed compact 1) := by
  intro hfix
  have heq := (phaseSeed_iterate_fixed_iff compact 1 (by simp)
    anchorFlip anchorFlip_unitary m).mp hfix
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) heq
  norm_num [anchorFlip] at hentry

-- The valid-frame condition matters: this nonidentity symmetry fixes the zero state.
example (compact : Bool) :
    transportState compact Unit anchorFlip (0 : State compact Unit) = 0 := by
  change transportState compact Unit anchorFlip
    ({ kernelIn := 0, phase := 0, direction := 0, content := fun _ => 0 } :
      State compact Unit) =
    ({ kernelIn := 0, phase := 0, direction := 0, content := fun _ => 0 } :
      State compact Unit)
  simp [transportState, sectionTransport, Drk.FPL.KernelSectionTransport.pullback]
  exact ⟨rfl, rfl⟩

#print axioms transportState_one
#print axioms eq_one_of_transportState_fixed
#print axioms transportState_fixed_iff
#print axioms phaseSeed_fixed_iff
#print axioms iterate_fixed_iff
#print axioms iterate_fixed_iff_initial_fixed
#print axioms phaseSeed_iterate_fixed_iff
