import Drk.Papers.NoFreeParameters.SymmetricCandidateStates

open Drk.FPL.SymmetricCandidateStates

#print axioms packet_kernel_nonzero
#print axioms coordinateAnchor_normSq
#print axioms axis_label_normSq
#print axioms three_labels_in_ball
#print axioms threeSectionPacket_phase_unit
#print axioms coordinateAnchor_ne_zero
#print axioms axis_section_fixed
#print axioms determinantPhase_fixed
#print axioms testPacket_stabilizer_fixed
#print axioms dimension_one_transverse_zero
#print axioms dimension_two_companion_response
#print axioms higher_dimension_packet_obstruction
#print axioms dimension_three_packet_obstruction
#print axioms dimension_four_packet_obstruction
#print axioms dimension_two_of_stabilizer_fixed_response
#print axioms dimension_two_of_actual_packet_output

example (c : Fin 3 → ℂ) :
    (testPacket false 3 (Fin 3) 1 0 c).kernelIn =
      Drk.FPL.KernelJetCarrier.kernel false 4 := rfl

example (c : Fin 4 → ℂ) :
    (testPacket true 4 (Fin 4) 1 0 c).kernelIn =
      Drk.FPL.KernelJetCarrier.kernel true 5 := rfl

example : (threeSectionPacket false 3 0).content 0 =
    Drk.FPL.KernelJetCarrier.kernelSection false 4 0 := by
  simp [threeSectionPacket, testPacket, threeCoefficients]

example (a : Fin 4) (j : Fin 3) :
    ∑ i, Complex.normSq ((threeCoefficients j • coordinateAnchor a) i) < 1 :=
  three_labels_in_ball a j
