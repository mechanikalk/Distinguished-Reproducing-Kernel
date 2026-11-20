import Drk.Papers.NoFreeParameters.Exhaustion
import Mathlib.LinearAlgebra.Dimension.Constructions

open Drk.FPL.Exhaustion

-- A genuine response-only model witnesses consistency of the new hypotheses.
example : complexLineModel.C7 := complexLineModel_satisfies.1

-- Bare C7 is equality, not a nonzero-line assertion. These are response
-- interfaces only, not DRK realizations or counterexamples to the datum.
example : ∃ R : ResponseData ℂ, R.C7 ∧ ¬ ∃ u ∈ R.absorber, u ≠ 0 := by
  refine ⟨⟨⊥, ⊥, le_rfl⟩, rfl, ?_⟩
  simp

example : ∃ R : ResponseData (Fin 2 → ℂ),
    R.C7 ∧ Module.finrank ℂ R.absorber = 2 := by
  refine ⟨⟨⊤, ⊤, le_rfl⟩, rfl, ?_⟩
  change Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2
  rw [finrank_top, Module.finrank_pi]
  simp

-- A two-dimensional full response with a one-dimensional absorber cannot satisfy C7.
private def transverseModel : ResponseData (Fin 2 → ℂ) where
  admitted := ⊤
  absorber := Submodule.span ℂ {Pi.single 0 1}
  absorber_le := le_top

example : ¬ transverseModel.C7 := by
  apply ResponseData.higher_dimensions_excluded transverseModel (n := 3) (by decide)
  · apply finrank_span_singleton
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · change Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2
    rw [finrank_top, Module.finrank_pi]
    simp

-- Dimension inference keeps C7, complex-line rank and response count visible.
example {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : ResponseData E) (n : ℕ) (hC7 : R.C7)
    (hline : Module.finrank ℂ R.absorber = 1)
    (hcount : Module.finrank ℂ R.admitted = n - 1) : n = 2 :=
  R.dimension_two hC7 hline hcount

-- The identification contradiction also applies over the REAL field. A
-- nonzero primitive line included in a one-channel image equals that image.
example : (⊤ : Submodule ℝ ℝ) = Submodule.span ℝ {(1 : ℝ)} := by
  apply absorber_eq_of_single_channel
  · exact le_top
  · exact ⟨1, Submodule.subset_span (Set.mem_singleton _), one_ne_zero⟩
  · intro u _ v _ hi
    have hcard := hi.fintype_card_le_finrank
    norm_num at hcard

#print axioms ResponseData.response_dimension_one
#print axioms ResponseData.scalar_containment_iff_c7
#print axioms ResponseData.dimension_two
#print axioms ResponseData.dimension_one_excluded
#print axioms ResponseData.higher_dimensions_excluded
#print axioms complexLineModel_satisfies
#print axioms independent_pair_of_absorber_mismatch
#print axioms absorber_eq_of_single_channel
#print axioms singleChannel_iff_eq
#print axioms ResponseData.c7_of_return_identity
