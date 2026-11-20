import Drk.Papers.NoFreeParameters.ProducedFrameNondegeneracy
import Drk.Papers.NoFreeParameters.PhaseSectionCalculation

noncomputable section
open Filter Matrix
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier Drk.FPL.ProducedPhaseReconstruction
open Drk.FPL.ProducedFrameNondegeneracy Drk.FPL.PhaseSectionCalculation

#print axioms det_ne_zero_of_gram
#print axioms actual_decoded_frame_gram
#print axioms consecutive_section_frame_gram
#print axioms recursive_consecutive_section_frame_gram
#print axioms same_presentations_recursive_gram
#print axioms actual_raw_consecutive_frame_gram
#print axioms decoded_gram_preserved
#print axioms decoded_nondegenerate_iff
#print axioms dimension_eq_two_of_fixed_noncollinear_vector

-- An actual half-radius packet supplies the marker and admission. Neither
-- a frame determinant nor a transverse-motion equation is an input. Both
-- kernel signs and every event, including the fourth return, are covered.
example (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) (m : ℕ) :
    let s := phaseAxisCandidate compact Unit δ (fun _ => (1 / 2 : ℂ))
    let B := decodedFrame
      (directionFromSection (1 / 2)
        ((((gluedProposal compact Unit).successor^[m]) s).content () : Section))
      (1 / 2)
      ((((gluedProposal compact Unit).successor^[m + 1]) s).content () : Section)
    B.conjTranspose * B = 1 ∧ B.det ≠ 0 := by
  apply recursive_consecutive_section_frame_gram compact Unit
    (phaseAxisCandidate_admitted compact Unit δ hδ (fun _ => (1 / 2 : ℂ)))
      () (by norm_num)
  change kernelSection compact 3 ![(1 / 2 : ℂ), 0] =
    kernelSection compact 3 ((1 / 2 : ℂ) • ![1, 0])
  apply congrArg (kernelSection compact 3)
  ext j
  fin_cases j <;> simp

-- Raw labels retain their radius: their Gram matrix is (1/4)I, not I.
-- The determinant is still nonzero without an inverse-radius readout.
example (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    let s := phaseAxisCandidate compact Unit δ (fun _ => (1 / 2 : ℂ))
    let C := columns (labelFromSection (s.content () : Section))
      (labelFromSection (((gluedProposal compact Unit).successor s).content () : Section))
    C.conjTranspose * C = (1 / 4 : ℂ) • 1 ∧ C.det ≠ 0 := by
  have h := actual_raw_consecutive_frame_gram compact Unit
    (phaseAxisCandidate_admitted compact Unit δ hδ (fun _ => (1 / 2 : ℂ)))
      () (by norm_num : (1 / 2 : ℂ) ≠ 0) (by
        change kernelSection compact 3 ![(1 / 2 : ℂ), 0] =
          kernelSection compact 3 ((1 / 2 : ℂ) • ![1, 0])
        apply congrArg (kernelSection compact 3)
        ext j
        fin_cases j <;> simp)
  norm_num at h ⊢
  exact h

-- The actual realized proposal supplies its presentation condition. The
-- fourth/fifth sections, not the initial/fourth sections, decode the frame.
example (compact : Bool)
    [TopologicalSpace (Kernel × State compact Unit)]
    [T2Space (Kernel × State compact Unit)]
    (s : State compact Unit) (hs : GluedAdmitted compact Unit s)
    (hsection : (s.content () : Section) =
      kernelSection compact 3 ((1 / 2 : ℂ) • s.direction)) :
    let P := gluedProposal compact Unit
    let B := decodedFrame
      (directionFromSection (1 / 2) (((P.successor^[4]) s).content () : Section))
      (1 / 2) (((P.successor^[5]) s).content () : Section)
    B.det ≠ 0 := by
  exact (same_presentations_recursive_gram compact Unit (gluedProposal compact Unit)
    (Drk.FPL.GeneratedSectionPresentations.presentations_realize compact Unit)
    hs () (by norm_num) hsection 4).2

-- The general selector needs no n-column frame. The input is one actual
-- noncollinear vector together with its full anchor-stabilizer fixedness.
example {n : ℕ} (a : Fin n) (v : Fin n → ℂ)
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (Pi.single a 1) = Pi.single a 1 → U.mulVec v = v)
    (hnoncollinear : ¬ ∃ c : ℂ, v = c • (Pi.single a 1 : Fin n → ℂ)) :
    n = 2 :=
  dimension_eq_two_of_fixed_noncollinear_vector a v hfixed hnoncollinear
