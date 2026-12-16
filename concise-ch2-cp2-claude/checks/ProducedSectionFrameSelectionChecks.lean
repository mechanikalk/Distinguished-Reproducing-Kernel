import Drk.Papers.NoFreeParameters.ProducedSectionFrameSelection

noncomputable section
open Matrix Drk.FPL.ProducedSectionFrameSelection Drk.FPL.CarriedAnchorFrame

#print axioms matrix_eq_one_of_fixed_nondegenerate_frame
#print axioms dimension_le_two_of_fixed_nondegenerate_frame
#print axioms actual_frame_fixed_of_allowed_presentation_symmetry
#print axioms dimension_le_two_of_testPacket_presentations
#print axioms dimension_le_two_of_consecutive_sections

-- A frame with any unit carried phase has no nontrivial matrix fixing all
-- its ordered columns. Its determinant is retained as δ, not reset to one.
example (δ : ℂ) (hδ : ‖δ‖ = 1) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hfix : U * frame δ (![1, 0] : Fin 2 → ℂ) = frame δ ![1, 0]) : U = 1 := by
  apply matrix_eq_one_of_fixed_nondegenerate_frame (frame δ ![1, 0]) U ?_ hfix
  have hunit : ∑ i : Fin 2, Complex.normSq ((![1, 0] : Fin 2 → ℂ) i) = 1 := by
    norm_num [Fin.sum_univ_two]
  rw [frame_det δ hunit]
  intro hz
  simp [hz] at hδ
