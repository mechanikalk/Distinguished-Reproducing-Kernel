import Drk.Papers.NoFreeParameters.CompactCubicTransport
import Drk.Papers.NoFreeParameters.TrivialCharacterProjection

/-!
The full compact cubic section carrier also supports a conjugate-linear
involution. Its function action is f(z) ↦ conjugate(f(conjugate(z))). This is
calculated on the entire ten-dimensional carrier, not only on its real metric
or on a selected low-dimensional slice. It conjugates the actual quarter input
to its inverse, while reversing complex scalars.

Thus the complex-linear inverse-conjugacy obstruction and this real-linear
transport are different categories. These calculations do not assert that the
full DRK specification admits such a transport, that a quaternionic phase group
acts on this carrier, or that an H/O candidate reproduces the actual datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicSemilinearTransport

open CompactCubicSections CompactCubicTransport KernelJetCarrier

/-- Coordinatewise scalar conjugation on all ten cubic coefficients. -/
-- Review role: SUPPORT | CompactCubicSemilinearTransport.conjugateCoefficients
def conjugateCoefficients : (Fin 10 → ℂ) ≃ₗ[ℝ] (Fin 10 → ℂ) where
  toFun c i := star (c i)
  invFun c i := star (c i)
  left_inv c := by ext i; exact star_star (c i)
  right_inv c := by ext i; exact star_star (c i)
  map_add' c d := by ext i; exact map_add (starRingEnd ℂ) (c i) (d i)
  map_smul' a c := by ext i; simp

/-- A real-linear involution on the entire derived compact section carrier. -/
-- Review role: SUPPORT | CompactCubicSemilinearTransport.conjugation
def conjugation : sectionSpace ≃ₗ[ℝ] sectionSpace :=
  (coordinateEquiv.restrictScalars ℝ).symm.trans
    (conjugateCoefficients.trans (coordinateEquiv.restrictScalars ℝ))

/-- The coefficient construction agrees with conjugation of the actual
polynomial function and its argument. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.synthesis_conjugated
theorem synthesis_conjugated (c : Fin 10 → ℂ) (z : Vec) :
    synthesis (conjugateCoefficients c) z =
      star (synthesis c (fun i => star (z i))) := by
  simp [synthesis_apply, conjugateCoefficients, monomial]

-- Review role: BRIDGE | CompactCubicSemilinearTransport.conjugation_coordinates
theorem conjugation_coordinates (c : Fin 10 → ℂ) :
    conjugation (coordinateEquiv c) = coordinateEquiv (conjugateCoefficients c) := by
  change coordinateEquiv (conjugateCoefficients (coordinateEquiv.symm (coordinateEquiv c))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Exact function law on every member of the full compact carrier. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.conjugation_apply
theorem conjugation_apply (f : sectionSpace) (z : Vec) :
    (conjugation f : Vec → ℂ) z = star ((f : Vec → ℂ) (fun i => star (z i))) := by
  obtain ⟨c, rfl⟩ := coordinateEquiv.surjective f
  rw [conjugation_coordinates]
  exact synthesis_conjugated c z

/-- The full finite-carrier action is precisely the previously defined
Galois involution restricted to actual compact section content. -/
-- Review role: BRIDGE | CompactCubicSemilinearTransport.conjugation_eq_galois
theorem conjugation_eq_galois (f : sectionSpace) :
    (conjugation f : Vec → ℂ) =
      TrivialCharacterProjection.galoisInvolution (f : Vec → ℂ) := by
  ext z
  exact conjugation_apply f z

/-- The same action on evaluation sections conjugates their labels. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.conjugation_kernel_section
theorem conjugation_kernel_section (w : Vec)
    (hf : kernelSection true 3 w ∈ sectionSpace) :
    (conjugation ⟨kernelSection true 3 w, hf⟩ : Vec → ℂ) =
      kernelSection true 3 (fun i => star (w i)) := by
  rw [conjugation_eq_galois]
  exact TrivialCharacterProjection.galois_kernelSection true 3 w

/-- Inverse transport is the same involution. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.conjugation_involutive
theorem conjugation_involutive (f : sectionSpace) : conjugation (conjugation f) = f := by
  apply Subtype.ext
  rw [conjugation_eq_galois, conjugation_eq_galois]
  exact TrivialCharacterProjection.galois_involutive _

/-- Evaluation at conjugated labels carries the conjugated scalar value. -/
-- Review role: BRIDGE | CompactCubicSemilinearTransport.conjugation_evaluation
theorem conjugation_evaluation (f : sectionSpace) (z : Vec) :
    (conjugation f : Vec → ℂ) (fun i => star (z i)) = star ((f : Vec → ℂ) z) := by
  rw [conjugation_apply]
  simp

/-- The construction is conjugate-linear over complex scalars, despite being
an ordinary linear equivalence over the real numbers. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.conjugation_complex_smul
theorem conjugation_complex_smul (a : ℂ) (f : sectionSpace) :
    conjugation (a • f) = star a • conjugation f := by
  apply Subtype.ext
  funext z
  simp [conjugation_apply]

/-- Even on the full compact kernel carrier, the calculated involution
cannot be represented as a complex-linear map. The origin section supplies
the constant nonzero witness. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.conjugation_not_complex_linear
theorem conjugation_not_complex_linear :
    ¬ ∃ T : sectionSpace →ₗ[ℂ] sectionSpace, ∀ f, T f = conjugation f := by
  rintro ⟨T, hT⟩
  let oneSection : sectionSpace := ⟨kernelSection true 3 (0 : Vec),
    kernel_sections_span_eq ▸ Submodule.subset_span (Set.mem_range_self (0 : Vec))⟩
  have h := T.map_smul Complex.I oneSection
  rw [hT, hT] at h
  have hz := congrArg (fun f : sectionSpace => (f : Vec → ℂ) 0) h
  simp only [conjugation_apply] at hz
  have hi := congrArg Complex.im hz
  norm_num [conjugation_apply, oneSection, kernelSection, kernel, overlap] at hi

/-- The actual quarter input is inverted by this real-linear involution. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.conjugation_inverts_quarter
theorem conjugation_inverts_quarter (f : sectionSpace) :
    conjugation (quarterInput (conjugation f)) = quarterInput.symm f := by
  obtain ⟨c, rfl⟩ := coordinateEquiv.surjective f
  rw [conjugation_coordinates]
  simp only [quarterInput, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  rw [conjugation_coordinates]
  apply congrArg coordinateEquiv
  ext i
  simp [conjugateCoefficients, coefficientQuarter]

/-- The same inversion is an actual conjugacy after restricting scalars to
ℝ. It therefore does not conflict with the complex-linear trace obstruction. -/
-- Review role: MAIN | CompactCubicSemilinearTransport.quarter_real_conjugacy
theorem quarter_real_conjugacy :
    conjugation.conj (quarterInput.toLinearMap.restrictScalars ℝ) =
      quarterInput.symm.toLinearMap.restrictScalars ℝ := by
  apply LinearMap.ext
  intro f
  have hi : conjugation.symm f = conjugation f := by
    apply conjugation.injective
    rw [LinearEquiv.apply_symm_apply, conjugation_involutive]
  change conjugation (quarterInput (conjugation.symm f)) = quarterInput.symm f
  rw [hi, conjugation_inverts_quarter]

end Drk.FPL.CompactCubicSemilinearTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
