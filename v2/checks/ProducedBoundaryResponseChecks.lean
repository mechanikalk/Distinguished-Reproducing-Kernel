import Drk.Papers.NoFreeParameters.ProducedBoundaryResponse

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open PhaseSectionCalculation RecursivePhaseWitness ActualPhaseResponseLine
open ProducedBoundaryResponse KernelJetCarrier

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- Both signed kernels have this actual produced anchor, with retained content.
example (compact : Bool) : producedAnchor (phaseSeed compact 1) = ![0, -1] := by
  change (sharedReturn 1 ![1, 0]).mulVec ![1, 0] = _
  rw [own_direction (by norm_num [Fin.sum_univ_two])]
  ext i
  fin_cases i <;> norm_num [CarriedAnchorFrame.companion]

-- Input horizontality and output verticality refer to different base points.
example (compact : Bool) :
    contact (phaseSeed compact 1).direction (responseVector (phaseSeed compact 1)) = 0 := by
  norm_num [contact, overlap, responseVector, phaseSeed, phaseAxisCandidate,
    axisCandidate, sectionCandidate, CarriedAnchorFrame.companion, Fin.sum_univ_two]

example (compact : Bool) :
    contact (producedAnchor (phaseSeed compact 1))
      (responseVector (phaseSeed compact 1)) = 1 :=
  (actual_contact_response (seed_admitted compact)).1

-- The probe is interior, and the actual maintained kernel detects its response.
example (compact : Bool) :
    ∑ i, Complex.normSq (interiorProbe (phaseSeed compact 1) i) = 1 / 4 :=
  interiorProbe_normSq (seed_admitted compact)

example (compact : Bool) :
    (jet 3 (producedAnchor (phaseSeed compact 1))
      (interiorProbe (phaseSeed compact 1))).im = 3 / 2 :=
  (actual_kernel_jet_response (seed_admitted compact)).2

-- The same actual input gives a horizontal-bracket witness for the response.
example (compact : Bool) :
    BoundaryLeviLayer.leviBracket (producedAnchor (phaseSeed compact 1))
      (phaseSeed compact 1).direction (Complex.I • (phaseSeed compact 1).direction) =
        (-2 : ℝ) • responseVector (phaseSeed compact 1) :=
  actual_levi_bracket (seed_admitted compact)

-- The geometric identification persists even at the fourth-cycle state.
example (compact : Bool) :
    responseLine (((gluedProposal compact Unit).successor^[4]) (phaseSeed compact 1)) =
      BoundaryLeviLayer.generatedLayer
        (producedAnchor (((gluedProposal compact Unit).successor^[4])
          (phaseSeed compact 1))) :=
  actual_recursive_line_eq_levi_layer (seed_admitted compact) 4

#print axioms jet_contact
#print axioms contact_from_kernel_derivative
#print axioms vertical_contact
#print axioms contact_zero_iff_horizontal
#print axioms tangent_decomposition
#print axioms actual_input_horizontal
#print axioms actual_response_is_vertical
#print axioms actual_vertical_derivative
#print axioms actual_contact_response
#print axioms actual_line_eq_vertical
#print axioms actual_line_eq_of_same_output_anchor
#print axioms actual_levi_bracket
#print axioms actual_line_eq_levi_layer
#print axioms actual_levi_layer_covariant
#print axioms actual_full_input_isotropy
#print axioms actual_recursive_line_eq_levi_layer
#print axioms interiorProbe_normSq
#print axioms actual_kernel_jet_response
