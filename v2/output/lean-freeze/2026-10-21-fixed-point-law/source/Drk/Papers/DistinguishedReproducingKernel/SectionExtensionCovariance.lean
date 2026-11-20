import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension

/-!
Covariance of the SAME completed section operator, derived from its calculated
images on every kernel label. Only the original image family has a Gram premise:
the transported family's Gram identity is derived. The proof uses dense-section
uniqueness and retains any prescribed section-line multiplier.

This does not choose the section images or identify them with an unspecified
DRK successor. The section family ranges over the entire existing RKHS domain,
not only a carried anchor line. No dimension or whole-state linearity is assumed.
-/

noncomputable section
namespace Drk.DRK.SectionExtensionCovariance

open scoped InnerProductSpace
open KernelSectionExtension

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

private theorem kernel_one_inner (z w : X) :
    ⟪RKHS.kerFun H z 1, RKHS.kerFun H w 1⟫_ℂ = RKHS.kernel H z w 1 := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

/-- Transport of all prescribed images supplies the successor Gram identity;
it need not be imposed a second time. The line factors are not discarded. -/
-- Review role: BRIDGE | SectionExtensionCovariance.gram_of_transported_images
theorem gram_of_transported_images (U : H ≃ₗᵢ[ℂ] H)
    (e : X → X) (he : Function.Surjective e) (α : X → ℂ)
    (hα : ∀ x, α x ≠ 0)
    (hsections : ∀ x, U (RKHS.kerFun H x 1) = α x • RKHS.kerFun H (e x) 1)
    (ψ χ : X → H) (hψ : GramPreserving ψ)
    (himages : ∀ x, U (ψ x) = α x • χ (e x)) : GramPreserving χ := by
  intro z w
  obtain ⟨z, rfl⟩ := he z
  obtain ⟨w, rfl⟩ := he w
  have h : ⟪α z • χ (e z), α w • χ (e w)⟫_ℂ =
      ⟪α z • RKHS.kerFun H (e z) 1, α w • RKHS.kerFun H (e w) 1⟫_ℂ := by
    rw [← himages z, ← himages w, ← hsections z, ← hsections w,
      U.inner_map_map, U.inner_map_map, hψ z w, kernel_one_inner]
  simp only [inner_smul_left, inner_smul_right, kernel_one_inner] at h
  exact mul_left_cancel₀ (star_ne_zero.mpr (hα z))
    (mul_left_cancel₀ (hα w) h)

/-- Covariant prescribed images determine covariance on the complete RKHS.
The same dense extension supplies both operators; no independent operator
representing either image family is introduced. -/
-- Review role: BRIDGE | SectionExtensionCovariance.operator_comp_covariant
theorem operator_comp_covariant (U : H ≃ₗᵢ[ℂ] H)
    (e : X → X) (he : Function.Surjective e) (α : X → ℂ)
    (hα : ∀ x, α x ≠ 0)
    (hsections : ∀ x, U (RKHS.kerFun H x 1) = α x • RKHS.kerFun H (e x) 1)
    (ψ χ : X → H) (hψ : GramPreserving ψ)
    (himages : ∀ x, U (ψ x) = α x • χ (e x)) :
    (operator χ).comp U.toLinearIsometry.toContinuousLinearMap =
      U.toLinearIsometry.toContinuousLinearMap.comp (operator ψ) := by
  have hχ := gram_of_transported_images U e he α hα hsections ψ χ hψ himages
  have heq := operator_unique ψ hψ
    (U.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((operator χ).comp U.toLinearIsometry.toContinuousLinearMap)) (by
        intro x
        change U.symm (operator χ (U (RKHS.kerFun H x 1))) = ψ x
        rw [hsections, map_smul, operator_section χ hχ, ← himages]
        exact U.symm_apply_apply (ψ x))
  apply ContinuousLinearMap.ext
  intro a
  have ha := congrArg (fun T : H →L[ℂ] H => U (T a)) heq
  simpa using ha.symm

/-- In an unweighted kernel symmetry, covariance of the evaluated section
images alone lifts to covariance of the completed operator on arbitrary content. -/
-- Review role: BRIDGE | SectionExtensionCovariance.operator_covariant
theorem operator_covariant (U : H ≃ₗᵢ[ℂ] H)
    (e : X → X) (he : Function.Surjective e)
    (hsections : ∀ x, U (RKHS.kerFun H x 1) = RKHS.kerFun H (e x) 1)
    (ψ χ : X → H) (hψ : GramPreserving ψ)
    (himages : ∀ x, χ (e x) = U (ψ x)) (a : H) :
    operator χ (U a) = U (operator ψ a) := by
  have h := operator_comp_covariant U e he (fun _ => 1) (by simp)
    (by simpa using hsections) ψ χ hψ (by simpa using fun x => (himages x).symm)
  exact congrArg (fun T : H →L[ℂ] H => T a) h

/-- Geometric label conjugacy and its prescribed line-factor cocycle supply
the full operator covariance. The second return's Gram identity is derived,
and the symmetry operator itself is reconstructed by `weightedUnitary`. -/
-- Review role: BRIDGE | SectionExtensionCovariance.weighted_geometric_covariant
theorem weighted_geometric_covariant
    (e : X → X) (he : Function.Surjective e) (μ : X → ℂ)
    (hμ : ∀ x, μ x ≠ 0)
    (heK : ∀ z w, μ z * star (μ w) * RKHS.kernel H (e z) (e w) 1 =
      RKHS.kernel H z w 1)
    (F G : X → X) (ρ σ : X → ℂ)
    (hFK : ∀ z w, ρ z * star (ρ w) * RKHS.kernel H (F z) (F w) 1 =
      RKHS.kernel H z w 1)
    (hconj : ∀ x, G (e x) = e (F x))
    (hweight : ∀ x, μ x * σ (e x) = ρ x * μ (F x)) (a : H) :
    operator (weightedImages G σ) (weightedUnitary e μ he hμ heK a) =
      weightedUnitary e μ he hμ heK (operator (weightedImages F ρ) a) := by
  have h := operator_comp_covariant (weightedUnitary e μ he hμ heK)
    e he (fun x => star (μ x)) (fun x => star_ne_zero.mpr (hμ x))
    (weightedUnitary_section e μ he hμ heK)
    (weightedImages F ρ) (weightedImages G σ) (weightedImages_gram F ρ hFK) (by
      intro x
      simp only [weightedImages, map_smul, weightedUnitary_section, smul_smul]
      rw [hconj]
      congr 1
      simpa only [star_mul, mul_comm] using congrArg star (hweight x).symm)
  exact congrArg (fun T : H →L[ℂ] H => T a) h

/-- The direct consumer of `G (e w) = e (F w)`: exact unweighted kernel
symmetries lift this same calculated label identity to every RKHS section. -/
-- Review role: BRIDGE | SectionExtensionCovariance.geometric_covariant
theorem geometric_covariant
    (e : X → X) (he : Function.Surjective e)
    (heK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (F G : X → X)
    (hFK : ∀ z w, RKHS.kernel H (F z) (F w) 1 = RKHS.kernel H z w 1)
    (hconj : ∀ x, G (e x) = e (F x)) (a : H) :
    operator (fun x => RKHS.kerFun H (G x) 1)
        (weightedUnitary e (fun _ => 1) he (by simp) (by simpa using heK) a) =
      weightedUnitary e (fun _ => 1) he (by simp) (by simpa using heK)
        (operator (fun x => RKHS.kerFun H (F x) 1) a) := by
  have h := weighted_geometric_covariant e he (fun _ => 1) (by simp) (by simpa using heK)
    F G (fun _ => 1) (fun _ => 1) (by simpa using hFK) hconj (by simp) a
  have hone (f : X → X) : weightedImages (H := H) f (fun _ => 1) =
      (fun x => RKHS.kerFun H (f x) 1) := by
    funext x
    simp [weightedImages]
  rw [hone F, hone G] at h
  exact h

/-- All three maps can be expressed by the same reconstructed operator API.
This is the unweighted geometric intertwining identity without a separately
provided Hilbert-space symmetry operator. -/
-- Review role: BRIDGE | SectionExtensionCovariance.geometric_operator_covariant
theorem geometric_operator_covariant
    (e : X → X) (he : Function.Surjective e)
    (heK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (F G : X → X)
    (hFK : ∀ z w, RKHS.kernel H (F z) (F w) 1 = RKHS.kernel H z w 1)
    (hconj : ∀ x, G (e x) = e (F x)) (a : H) :
    operator (fun x => RKHS.kerFun H (G x) 1)
        (operator (fun x => RKHS.kerFun H (e x) 1) a) =
      operator (fun x => RKHS.kerFun H (e x) 1)
        (operator (fun x => RKHS.kerFun H (F x) 1) a) := by
  have hone : weightedImages (H := H) e (fun _ => 1) =
      (fun x => RKHS.kerFun H (e x) 1) := by
    funext x
    simp [weightedImages]
  have hU (v : H) :
      weightedUnitary e (fun _ => 1) he (by simp) (by simpa using heK) v =
        operator (fun x => RKHS.kerFun H (e x) 1) v := by
    change operator (weightedImages e (fun _ => 1)) v = _
    rw [hone]
  simpa only [hU] using geometric_covariant e he heK F G hFK hconj a

end Drk.DRK.SectionExtensionCovariance
