import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension

/-!
Check that the construction gives a single operator on all sections, and that
an onto kernel symmetry has the expected inverse on the same kernel sections.
The final test recovers a nontrivial common phase on an entire scalar RKHS.
These test the operator-construction layer, not a complete DRK realization.
-/

noncomputable section
open Drk.DRK.KernelSectionExtension
open scoped InnerProductSpace

section Symmetry

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

private theorem symmetryGram (f : X → X)
    (hK : ∀ z w, RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1) :
    GramPreserving (fun x => RKHS.kerFun H (f x) 1) := by
  intro z w
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simpa using hK z w

private def symmetryOperator (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1) : H ≃ₗᵢ[ℂ] H :=
  unitaryOfWeightedSections (fun x => RKHS.kerFun H (e x) 1) (symmetryGram e hK)
    e (fun _ => 1) e.surjective (by simp) (by simp)

-- The inverse transports every evaluation section back along the SAME label map.
example (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1) (x : X) :
    (symmetryOperator e hK).symm (RKHS.kerFun H x 1) = RKHS.kerFun H (e.symm x) 1 := by
  apply (symmetryOperator e hK).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change RKHS.kerFun H x 1 =
    operator (fun z => RKHS.kerFun H (e z) 1) (RKHS.kerFun H (e.symm x) 1)
  rw [operator_section _ (symmetryGram e hK), e.apply_symm_apply]

-- The forced line multiplier remains in the inverse; it is not normalized away.
example (e : X ≃ X) (μ : X → ℂ) (hμ : ∀ x, μ x ≠ 0)
    (hcov : ∀ z w, μ z * star (μ w) * RKHS.kernel H (e z) (e w) 1 =
      RKHS.kernel H z w 1) (x : X) :
    (weightedUnitary e μ e.surjective hμ hcov).symm (RKHS.kerFun H (e x) 1) =
      (star (μ x))⁻¹ • RKHS.kerFun H x 1 := by
  apply (weightedUnitary e μ e.surjective hμ hcov).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, weightedUnitary_section,
    smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr (hμ x)), one_smul]

-- The completed Hilbert operator is the same function pullback on arbitrary
-- section content, not only on the dense family of evaluation sections.
example (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (a : H) (x : X) :
    (weightedUnitary e (fun _ => 1) e.surjective (by simp)
      (by simpa using hK) a) x = a (e.symm x) := by
  rw [weightedUnitary_apply]
  simp

end Symmetry

section Phase

private instance : RKHS ℂ ℂ Unit ℂ where
  coeCLM := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
  coeCLM_injective := by
    intro z w h
    exact congrFun h ()

private def phaseImage (x : Unit) : ℂ := Complex.I • RKHS.kerFun ℂ x 1

private theorem phaseGram : GramPreserving phaseImage := by
  intro z w
  simp only [phaseImage, inner_smul_left, inner_smul_right, Complex.conj_I]
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp [← mul_assoc]

-- The whole RKHS operator is reconstructed from section images, not passed in.
example (f : ℂ) : operator phaseImage f = Complex.I • f := by
  have h := operator_unique phaseImage phaseGram
    (Complex.I • ContinuousLinearMap.id ℂ ℂ) (fun _ => rfl)
  exact congrArg (fun T : ℂ →L[ℂ] ℂ => T f) h

end Phase

#print axioms operator_section
#print axioms operator_kernel_vector
#print axioms returnsKernel
#print axioms inner_preserved
#print axioms norm_preserved
#print axioms operator_unique
#print axioms operator_surjective_of_weighted_sections
#print axioms unitaryOfWeightedSections
#print axioms weightedImages_gram
#print axioms weightedUnitary_section
#print axioms weightedUnitary_evaluation
#print axioms weightedUnitary_apply
