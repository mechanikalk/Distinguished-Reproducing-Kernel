import Drk.Papers.NoFreeParameters.ProducedPhaseReconstruction
import Drk.Papers.NoFreeParameters.PhaseSectionCalculation

noncomputable section
open Drk.FPL.ProducedPhaseReconstruction Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.IntrinsicPhaseSuccessor Drk.FPL.PhaseSectionCalculation
open Drk.FPL.KernelJetCarrier

#print axioms kernel_section_spatial_derivative
#print axioms labelFromSection_kernelSection
#print axioms directionFromSection_kernelSection
#print axioms decodedFrame_det
#print axioms collinear_columns_det_zero
#print axioms nonzero_determinant_forces_noncollinearity
#print axioms reconstructed_phase_forces_noncollinearity
#print axioms actual_cross_determinant
#print axioms actual_successor_transverse
#print axioms actual_marker_section
#print axioms actual_direction_from_section
#print axioms actual_decoded_direction_transverse
#print axioms actual_decoded_frame
#print axioms actual_phase_from_produced
#print axioms actual_reconstructed_successor_frame
#print axioms actual_frame_and_transport_determinants

-- Complex marker coefficients are decoded, not replaced by their modulus.
example (compact : Bool) (u : Vec) :
    directionFromSection Complex.I (kernelSection compact 3 (Complex.I • u)) = u :=
  directionFromSection_kernelSection compact u Complex.I_ne_zero

-- Arbitrary additional sections are retained. No special axial marker or
-- scalar mixing coefficient is required for actual anchor transversality.
example (compact : Bool) (Index : Type*) (labels : Index → Vec) :
    ¬ ∃ a : ℂ,
      ((gluedProposal compact Index).successor (sectionCandidate compact Index labels)).direction =
        a • (sectionCandidate compact Index labels).direction :=
  actual_successor_transverse compact Index (sectionCandidate_admitted compact Index labels)

-- A nonreal determinant phase differs from the transport determinant on
-- BOTH compact flags. The same actual successor supplies every readout.
example (compact : Bool) :
    let s := phaseAxisCandidate compact Unit Complex.I (fun _ => (1 / 2 : ℂ))
    let f : Section := ((gluedProposal compact Unit).successor s).content ()
    phaseFromProduced s.direction (1 / 2) f = Complex.I ∧
      (reconstructedSuccessorFrame s.direction (1 / 2) f).det = Complex.I ∧
      (stateGenerator s).det = 1 ∧
      phaseFromProduced s.direction (1 / 2) f ≠ (stateGenerator s).det := by
  let s := phaseAxisCandidate compact Unit Complex.I (fun _ => (1 / 2 : ℂ))
  have hs : GluedAdmitted compact Unit s :=
    phaseAxisCandidate_admitted compact Unit Complex.I (by simp) (fun _ => (1 / 2 : ℂ))
  have hm : (s.content () : Section) = kernelSection compact 3 ((1 / 2 : ℂ) • s.direction) := by
    simp [s, phaseAxisCandidate, axisCandidate, sectionCandidate]
  have hp := actual_phase_from_produced compact Unit hs () (by norm_num : (1 / 2 : ℂ) ≠ 0) hm
  have hd := actual_frame_and_transport_determinants compact Unit hs ()
    (by norm_num : (1 / 2 : ℂ) ≠ 0) hm
  refine ⟨hp, hd.2.1, hd.2.2, ?_⟩
  rw [hp, hd.2.2]
  norm_num [s, phaseAxisCandidate, axisCandidate, sectionCandidate, Complex.ext_iff]
