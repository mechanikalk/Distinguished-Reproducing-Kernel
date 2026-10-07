import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor

noncomputable section
open Drk.FPL.IntrinsicPhaseSuccessor Drk.FPL.GlobalReturnSuccessor

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

#print axioms glued_generator
#print axioms glued_step_admitted
#print axioms glued_branch
#print axioms glued_orbit_eq_fixed
#print axioms phase_curve_admitted
#print axioms phase_successor_direction
#print axioms phase_successor_direction_derivative
#print axioms phase_successor_direction_nonzero
#print axioms phase_successor_direction_transverse
#print axioms sectionCandidate_admitted
#print axioms sectionCandidate_actual_output
#print axioms coordinate_return
#print axioms sectionCandidate_successor_direction
#print axioms sectionCandidate_successor_content
#print axioms sectionCandidate_phase_derivative
#print axioms axisCandidate_content
#print axioms axisCandidate_successor_content
#print axioms axis_labels_in_ball
#print axioms asPacket_successor
#print axioms axisCandidate_asPacket

-- CH2 uses actual inverse-cubic section content and the same produced quarter.
example (Index : Type*) (r : Index → ℂ) (i : Index) (z : Vec) :
    ((axisCandidate false Index r).content i : Section) z =
      ((1 - z 0 * star (r i)) ^ 3)⁻¹ ∧
    (((gluedProposal false Index).successor (axisCandidate false Index r)).content i :
      Section) z = ((1 + z 1 * star (r i)) ^ 3)⁻¹ := by
  exact ⟨axisCandidate_content false Index r i z,
    axisCandidate_successor_content false Index r i z⟩

-- CP2 keeps the compact cubic formula; the sign changes under the same action.
example (Index : Type*) (r : Index → ℂ) (i : Index) (z : Vec) :
    ((axisCandidate true Index r).content i : Section) z =
      (1 + z 0 * star (r i)) ^ 3 ∧
    (((gluedProposal true Index).successor (axisCandidate true Index r)).content i :
      Section) z = (1 - z 1 * star (r i)) ^ 3 := by
  exact ⟨axisCandidate_content true Index r i z,
    axisCandidate_successor_content true Index r i z⟩

-- Admission, actual produced anchor and actual phase derivative belong to one proposal.
example (compact : Bool) (Index : Type*) (labels : Index → Vec) :
    (gluedDomain compact Index).admitted (sectionCandidate compact Index labels) ∧
    ((gluedProposal compact Index).successor
      (sectionCandidate compact Index labels)).direction = ![0, -1] ∧
    HasDerivAt
      (fun t : ℝ => ((gluedProposal compact Index).successor
        (phaseCurve compact Index (sectionCandidate compact Index labels) t)).direction)
      ![0, -Complex.I] 0 :=
  ⟨sectionCandidate_admitted compact Index labels,
    sectionCandidate_successor_direction compact Index labels,
    sectionCandidate_phase_derivative compact Index labels⟩

-- The noncompact example has both its original and produced labels inside the ball.
example :
    (∑ j, Complex.normSq ((![(1 / 2 : ℂ), 0] : Vec) j)) < 1 ∧
    (∑ j, Complex.normSq ((![0, -(1 / 2 : ℂ)] : Vec) j)) < 1 := by
  exact axis_labels_in_ball Unit (fun _ => (1 / 2 : ℂ)) (by intro _; norm_num) ()
