import Drk.Papers.NoFreeParameters.CompactCubicSemilinearTransport

noncomputable section
open Drk.FPL CompactCubicSections CompactCubicTransport CompactCubicSemilinearTransport

-- The full ten-coordinate carrier, not a chosen complex line, is used.
example (c : Fin 10 → ℂ) :
    conjugation (coordinateEquiv c) =
      coordinateEquiv (fun i => star (c i)) := conjugation_coordinates c

-- The existing function involution and the new full-carrier restriction agree.
example (f : sectionSpace) :
    (conjugation f : Vec → ℂ) =
      TrivialCharacterProjection.galoisInvolution (f : Vec → ℂ) :=
  conjugation_eq_galois f

-- Finite content is transported with CONJUGATED complex coefficients.
example (c : Fin 10 → ℂ) (f : Fin 10 → sectionSpace) :
    conjugation (∑ i, c i • f i) = ∑ i, star (c i) • conjugation (f i) := by
  simp only [map_sum, conjugation_complex_smul]

-- Evaluated scalar transport is conjugated as well as label transport.
example (f : sectionSpace) (z : Vec) :
    (conjugation f : Vec → ℂ) (TrivialCharacterProjection.conjugatePoint z) =
      star ((f : Vec → ℂ) z) := conjugation_evaluation f z

-- Positive test: an actual real-linear inverter exists on the entire carrier.
example : ∃ J : sectionSpace ≃ₗ[ℝ] sectionSpace,
    J.conj (quarterInput.toLinearMap.restrictScalars ℝ) =
      quarterInput.symm.toLinearMap.restrictScalars ℝ :=
  ⟨conjugation, quarter_real_conjugacy⟩

-- This does not contradict the unequal complex traces: the inverter is not
-- a complex-linear map on that same carrier.
example : ¬ ∃ T : sectionSpace →ₗ[ℂ] sectionSpace,
    ∀ f, T f = conjugation f := conjugation_not_complex_linear

-- Four transported operations cancel exactly on actual full section content.
example (f : sectionSpace) :
    quarterInput (conjugation (quarterInput (conjugation f))) = f := by
  rw [conjugation_inverts_quarter, LinearEquiv.apply_symm_apply]

#print axioms synthesis_conjugated
#print axioms conjugation_coordinates
#print axioms conjugation_apply
#print axioms conjugation_eq_galois
#print axioms conjugation_kernel_section
#print axioms conjugation_involutive
#print axioms conjugation_evaluation
#print axioms conjugation_complex_smul
#print axioms conjugation_not_complex_linear
#print axioms conjugation_inverts_quarter
#print axioms quarter_real_conjugacy
