import Drk.Papers.DistinguishedReproducingKernel.KernelTransport
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Construct one operator on the full existing RKHS from its computed images of
all kernel sections. Exact Gram return makes every finite linear relation
between the sections a relation between their images. Their dense span then
determines a unique continuous complex-linear extension, which is isometric.

The section images and their Gram identity are construction data to calculate
for the same return, not a new DRK axiom. No operator, norm preservation,
dimension, scalar quadratic, or response exhaustion is supplied. This module
does not identify a geometric section action with the whole-state successor.
-/

noncomputable section
namespace Drk.DRK.KernelSectionExtension

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The calculated images preserve the SAME maintained RKHS kernel. -/
-- Review role: BRIDGE | KernelSectionExtension.GramPreserving
def GramPreserving (ψ : X → H) : Prop :=
  ∀ z w, ⟪ψ z, ψ w⟫_ℂ = RKHS.kernel H z w 1

private theorem kernel_one_inner (z w : X) :
    ⟪RKHS.kerFun H z 1, RKHS.kerFun H w 1⟫_ℂ = RKHS.kernel H z w 1 := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

private theorem combinations_inner (ψ : X → H) (hψ : GramPreserving ψ)
    (c d : X →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ ψ c, Finsupp.linearCombination ℂ ψ d⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c,
        Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) d⟫_ℂ := by
  have hψ' : ∀ z w, ⟪ψ z, ψ w⟫_ℂ = RKHS.kernel H z w 1 := hψ
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, hψ', kernel_one_inner]

private theorem combinations_norm (ψ : X → H) (hψ : GramPreserving ψ)
    (c : X →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ ψ c‖ =
      ‖Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    combinations_inner ψ hψ]

private theorem sectionCombination_dense :
    DenseRange (Finsupp.linearCombination ℂ (fun x : X => RKHS.kerFun H x 1)) := by
  have hspan : Submodule.span ℂ (Set.range (fun x : X => RKHS.kerFun H x 1)) =
      Submodule.span ℂ {RKHS.kerFun H x v | (x : X) (v : ℂ)} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, 1, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, v, rfl⟩
      have hscale : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
        simpa using (RKHS.kerFun H x).map_smul v (1 : ℂ)
      rw [hscale]
      exact Submodule.smul_mem _ v (Submodule.subset_span (Set.mem_range_self x))
  change Dense ((LinearMap.range
    (Finsupp.linearCombination ℂ (fun x : X => RKHS.kerFun H x 1))) : Set H)
  rw [Finsupp.range_linearCombination, hspan, dense_iff_closure_eq,
    ← Submodule.topologicalClosure_coe, RKHS.kerFun_dense, Submodule.top_coe]

/-- Extend the computed section images. The theorems below establish its
specified action when their Gram identity has been calculated. -/
-- Review role: BRIDGE | KernelSectionExtension.operator
def operator (ψ : X → H) : H →L[ℂ] H :=
  (Finsupp.linearCombination ℂ ψ).extendOfNorm
    (Finsupp.linearCombination ℂ (fun x : X => RKHS.kerFun H x 1))

/-- The constructed full operator has precisely the prescribed section images. -/
-- Review role: BRIDGE | KernelSectionExtension.operator_section
theorem operator_section (ψ : X → H) (hψ : GramPreserving ψ) (x : X) :
    operator ψ (RKHS.kerFun H x 1) = ψ x := by
  have he := LinearMap.extendOfNorm_eq (sectionCombination_dense (X := X) (H := H))
    (f := Finsupp.linearCombination ℂ ψ)
    ⟨1, fun c => by rw [one_mul, combinations_norm ψ hψ]⟩ (Finsupp.single x 1)
  simpa [operator] using he

/-- All scalar kernel vectors are transported by the same constructed map. -/
-- Review role: BRIDGE | KernelSectionExtension.operator_kernel_vector
theorem operator_kernel_vector (ψ : X → H) (hψ : GramPreserving ψ) (x : X) (c : ℂ) :
    operator ψ (RKHS.kerFun H x c) = c • ψ x := by
  have hscale : RKHS.kerFun H x c = c • RKHS.kerFun H x 1 := by
    simpa using (RKHS.kerFun H x).map_smul c (1 : ℂ)
  rw [hscale, map_smul, operator_section ψ hψ]

/-- The existing exact-kernel interface is a consequence of construction. -/
-- Review role: BRIDGE | KernelSectionExtension.returnsKernel
theorem returnsKernel (ψ : X → H) (hψ : GramPreserving ψ) :
    KernelTransport.ReturnsKernel (operator ψ) := by
  intro z w
  rw [operator_section ψ hψ, operator_section ψ hψ]
  exact hψ z w

/-- Exact Gram return determines the inner product on the complete section space. -/
-- Review role: BRIDGE | KernelSectionExtension.inner_preserved
theorem inner_preserved (ψ : X → H) (hψ : GramPreserving ψ) (f g : H) :
    ⟪operator ψ f, operator ψ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  KernelTransport.inner_preserved _ (returnsKernel ψ hψ) f g

-- Review role: BRIDGE | KernelSectionExtension.norm_preserved
theorem norm_preserved (ψ : X → H) (hψ : GramPreserving ψ) (f : H) :
    ‖operator ψ f‖ = ‖f‖ :=
  KernelTransport.norm_preserved _ (returnsKernel ψ hψ) f

/-- The same operator bundled as an isometry; no new operator is selected. -/
-- Review role: BRIDGE | KernelSectionExtension.isometry
def isometry (ψ : X → H) (hψ : GramPreserving ψ) : H →ₗᵢ[ℂ] H :=
  (operator ψ).toLinearMap.isometryOfInner (inner_preserved ψ hψ)

/-- Agreement on the kernel sections fixes the entire continuous operator. -/
-- Review role: BRIDGE | KernelSectionExtension.operator_unique
theorem operator_unique (ψ : X → H) (hψ : GramPreserving ψ) (T : H →L[ℂ] H)
    (hT : ∀ x, T (RKHS.kerFun H x 1) = ψ x) : operator ψ = T := by
  apply ContinuousLinearMap.ext_on
    (s := {RKHS.kerFun H x c | (x : X) (c : ℂ)})
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, RKHS.kerFun_dense,
      Submodule.top_coe]
  · rintro _ ⟨x, c, rfl⟩
    rw [operator_kernel_vector ψ hψ]
    have hscale : RKHS.kerFun H x c = c • RKHS.kerFun H x 1 := by
      simpa using (RKHS.kerFun H x).map_smul c (1 : ℂ)
    rw [hscale, map_smul, hT]

/-- If the same section-label update is onto and its line factors are nonzero,
the constructed isometry is onto the full RKHS. An actual admitted-label update
can obtain onto-ness from the existing predecessor theorem. -/
-- Review role: BRIDGE | KernelSectionExtension.operator_surjective_of_weighted_sections
theorem operator_surjective_of_weighted_sections
    (ψ : X → H) (hψ : GramPreserving ψ) (f : X → X) (a : X → ℂ)
    (hf : Function.Surjective f) (ha : ∀ x, a x ≠ 0)
    (himages : ∀ x, ψ x = a x • RKHS.kerFun H (f x) 1) :
    Function.Surjective (operator ψ) := by
  let S : Submodule ℂ H := LinearMap.range (operator ψ).toLinearMap
  have hclosed : IsClosed (S : Set H) :=
    (isometry ψ hψ).isometry.isClosedEmbedding.isClosed_range
  have hsections : Submodule.span ℂ {RKHS.kerFun H x c | (x : X) (c : ℂ)} ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, c, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨(c / a x) • RKHS.kerFun H x 1, ?_⟩
    change operator ψ ((c / a x) • RKHS.kerFun H x 1) = RKHS.kerFun H (f x) c
    rw [map_smul, operator_section ψ hψ, himages x, smul_smul,
      div_mul_cancel₀ c (ha x)]
    simpa using ((RKHS.kerFun H (f x)).map_smul c (1 : ℂ)).symm
  have htop : S = ⊤ := by
    apply top_unique
    rw [← RKHS.kerFun_dense (𝕜 := ℂ) (H := H) (X := X) (V := ℂ)]
    exact Submodule.topologicalClosure_minimal _ hsections hclosed
  exact LinearMap.range_eq_top.mp htop

/-- Bundle that same constructed map as a unitary equivalence. This uses the
calculated section images; no independently supplied Hilbert operator occurs. -/
-- Review role: BRIDGE | KernelSectionExtension.unitaryOfWeightedSections
def unitaryOfWeightedSections
    (ψ : X → H) (hψ : GramPreserving ψ) (f : X → X) (a : X → ℂ)
    (hf : Function.Surjective f) (ha : ∀ x, a x ≠ 0)
    (himages : ∀ x, ψ x = a x • RKHS.kerFun H (f x) 1) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (isometry ψ hψ)
    (operator_surjective_of_weighted_sections ψ hψ f a hf ha himages)

/-- The section images of one weighted geometric action. The conjugate is
forced by kernel-section transport, with the RKHS inner product linear second. -/
-- Review role: SUPPORT | KernelSectionExtension.weightedImages
def weightedImages (f : X → X) (μ : X → ℂ) (x : X) : H :=
  star (μ x) • RKHS.kerFun H (f x) 1

/-- The already calculated weighted kernel covariance supplies the section
Gram identity; it is not requested again as an independent operator input. -/
-- Review role: BRIDGE | KernelSectionExtension.weightedImages_gram
theorem weightedImages_gram (f : X → X) (μ : X → ℂ)
    (hcov : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1) : GramPreserving (weightedImages (H := H) f μ) := by
  intro z w
  simp only [weightedImages, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_star, kernel_one_inner, ← mul_assoc]
  simpa only [mul_comm (star (μ w)) (μ z)] using hcov z w

/-- Construct the full unitary from one onto label action and its calculated
kernel covariance, retaining every prescribed nonzero line factor. -/
-- Review role: BRIDGE | KernelSectionExtension.weightedUnitary
def weightedUnitary (f : X → X) (μ : X → ℂ) (hf : Function.Surjective f)
    (hμ : ∀ x, μ x ≠ 0)
    (hcov : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1) : H ≃ₗᵢ[ℂ] H :=
  unitaryOfWeightedSections (weightedImages f μ) (weightedImages_gram f μ hcov)
    f (fun x => star (μ x)) hf (fun x => star_ne_zero.mpr (hμ x)) (fun _ => rfl)

/-- Every evaluation section belongs to this same reconstructed unitary. -/
-- Review role: BRIDGE | KernelSectionExtension.weightedUnitary_section
theorem weightedUnitary_section (f : X → X) (μ : X → ℂ) (hf : Function.Surjective f)
    (hμ : ∀ x, μ x ≠ 0)
    (hcov : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1) (x : X) :
    weightedUnitary f μ hf hμ hcov (RKHS.kerFun H x 1) =
      star (μ x) • RKHS.kerFun H (f x) 1 :=
  operator_section _ (weightedImages_gram f μ hcov) x

/-- Reproducing evaluation identifies the constructed operator on EVERY section
with the weighted action, not only with its kernel-section images. -/
-- Review role: BRIDGE | KernelSectionExtension.weightedUnitary_evaluation
theorem weightedUnitary_evaluation (f : X → X) (μ : X → ℂ)
    (hf : Function.Surjective f) (hμ : ∀ x, μ x ≠ 0)
    (hcov : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1) (a : H) (x : X) :
    μ x * (weightedUnitary f μ hf hμ hcov a) (f x) = a x := by
  have h := (weightedUnitary f μ hf hμ hcov).inner_map_map (RKHS.kerFun H x 1) a
  rw [weightedUnitary_section] at h
  simp only [inner_smul_left, starRingEnd_apply, star_star, RKHS.kerFun_inner] at h
  simpa using h

/-- With an inverse label map, the complete operator is exactly the prescribed
weighted inverse pullback. Kernel, weights, and section space remain fixed. -/
-- Review role: BRIDGE | KernelSectionExtension.weightedUnitary_apply
theorem weightedUnitary_apply (f : X ≃ X) (μ : X → ℂ) (hμ : ∀ x, μ x ≠ 0)
    (hcov : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1) (a : H) (x : X) :
    (weightedUnitary f μ f.surjective hμ hcov a) x =
      (μ (f.symm x))⁻¹ * a (f.symm x) := by
  have h := weightedUnitary_evaluation f μ f.surjective hμ hcov a (f.symm x)
  rw [f.apply_symm_apply] at h
  calc
    _ = (μ (f.symm x))⁻¹ *
        (μ (f.symm x) * (weightedUnitary f μ f.surjective hμ hcov a) x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (hμ (f.symm x)), one_mul]
    _ = _ := by rw [h]

end Drk.DRK.KernelSectionExtension
