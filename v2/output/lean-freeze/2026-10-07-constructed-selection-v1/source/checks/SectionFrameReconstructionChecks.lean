import Drk.Papers.NoFreeParameters.SectionFrameReconstruction
import Drk.Papers.NoFreeParameters.ProducedPhaseReconstruction
import Drk.Papers.NoFreeParameters.PhaseSectionCalculation

noncomputable section
open Drk.FPL.SectionFrameReconstruction Drk.FPL.KernelJetCarrier
open Drk.FPL.IntrinsicPhaseSuccessor Drk.FPL.PhaseSectionCalculation

#print axioms Drk.FPL.SectionFrameReconstruction.kernel_spatial_derivative
#print axioms Drk.FPL.SectionFrameReconstruction.labelFromSection_kernelSection
#print axioms Drk.FPL.SectionFrameReconstruction.labelFromSection_pullback
#print axioms frameFromSections_labels
#print axioms frameFromSections_covariant
#print axioms frame_determinant_covariant
#print axioms axial_sections_frame_determinant_zero

-- Generalization keeps exactly the existing C2 degree-three decoder.
example (f : Section 2) :
    labelFromSection 3 f = Drk.FPL.ProducedPhaseReconstruction.labelFromSection f := rfl

-- One retained marker at two consecutive actual events decodes a nonzero
-- frame. Both labels have radius one half, and the carried phase is i.
example (compact : Bool) :
    let s := phaseAxisCandidate compact Unit Complex.I (fun _ => (1 / 2 : ℂ))
    let f : Fin 2 → Section 2 :=
      ![(s.content () : Section 2),
        (((gluedProposal compact Unit).successor s).content () : Section 2)]
    (frameFromSections 3 f).det = -(Complex.I / 4) := by
  let s := phaseAxisCandidate compact Unit Complex.I (fun _ => (1 / 2 : ℂ))
  let f : Fin 2 → Section 2 :=
    ![(s.content () : Section 2),
      (((gluedProposal compact Unit).successor s).content () : Section 2)]
  let w : Fin 2 → Vec 2 := ![![(1 / 2 : ℂ), 0], ![0, -(Complex.I * (1 / 2))]]
  have hsections : ∀ j, f j = kernelSection compact 3 (w j) := by
    intro j
    fin_cases j
    · rfl
    · exact phaseAxisCandidate_successor_content compact Unit Complex.I
        (fun _ => (1 / 2 : ℂ)) ()
  change (frameFromSections 3 f).det = -(Complex.I / 4)
  rw [frameFromSections_labels compact 3 (by decide) f w hsections]
  norm_num [Matrix.det_fin_two, w, Complex.ext_iff]
