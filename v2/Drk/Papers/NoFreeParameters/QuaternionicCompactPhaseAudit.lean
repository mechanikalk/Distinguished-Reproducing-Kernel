import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Drk.Papers.NoFreeParameters.QuaternionicCoordinateRestriction

/-!
A direct test of extending the actual compact scalar kernel to quaternionic
coordinates. Simultaneous conjugation by quaternion j is a real-linear
isometry and bracket automorphism. It preserves the explicit complex slice,
where its action is complex conjugation, and inverts the actual anchor-fixing
quarter phase. On two interior probes it changes the literal compact kernel.

Consequently no complex scalar kernel on this quaternionic carrier can both
restrict to the actual compact cubic kernel and be exactly invariant under
this calculated geometric symmetry. This is an extension obstruction, not
a proof that every quaternionic DRK candidate has the required restriction.
Conjugated-value or weighted kernel transport is not exact scalar invariance.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCompactPhaseAudit

open Quaternion QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
open QuaternionicPhaseEmbedding QuaternionicPhaseCharacter KernelJetCarrier

private theorem j_norm : normSq jUnit = 1 := by
  norm_num [jUnit, normSq_def']

/-- Inner conjugation by j on both quaternionic coordinates. This is distinct
from left multiplication by j on the second coordinate. -/
-- Review role: SUPPORT | QuaternionicCompactPhaseAudit.reflection
def reflection : QuaternionicPhaseEmbedding.Vec ≃ₗ[ℝ] QuaternionicPhaseEmbedding.Vec :=
  horizontalConjugation 2 jUnit j_norm

/-- The symmetry preserves the actual real horizontal metric. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.reflection_gram
theorem reflection_gram (x y : QuaternionicPhaseEmbedding.Vec) :
    horizontalGram (reflection x) (reflection y) = horizontalGram x y :=
  horizontalConjugation_preserves_gram jUnit j_norm x y

/-- The same symmetry transports the full vector-valued boundary bracket. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.reflection_bracket
theorem reflection_bracket (x y : QuaternionicPhaseEmbedding.Vec) :
    bracket (reflection x) (reflection y) =
      verticalAction jUnit j_norm (bracket x y) :=
  horizontalConjugation_bracket jUnit j_norm x y

/-- The inverse is the same real-linear symmetry. -/
-- Review role: BRIDGE | QuaternionicCompactPhaseAudit.reflection_involutive
theorem reflection_involutive (x : QuaternionicPhaseEmbedding.Vec) :
    reflection (reflection x) = x := by
  funext a
  apply Quaternion.ext <;> simp [reflection, horizontalConjugation, conjugation, jUnit]

/-- The complex slice is preserved, with conjugation of BOTH coordinates. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.reflection_slice
theorem reflection_slice (z : Fin 2 → ℂ) :
    reflection (complexVector z) = complexVector (fun a => star (z a)) := by
  funext a
  apply Quaternion.ext <;>
    simp [reflection, horizontalConjugation, conjugation, jUnit,
      complexVector, complexScalar]

/-- The actual quarter circle embeds with its specified action, not a
balanced replacement or a freely chosen scalar weight. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.quarter_slice
theorem quarter_slice (z : Fin 2 → ℂ) :
    anchorTransport iPhase (complexVector z) = complexVector
      ((ActualPhaseCharacter.axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  simpa only [circleEmbedding_i] using actual_axis_intertwining iCircle z

/-- Reflection conjugates that actual quaternionic quarter rotation to its
inverse. This relation is calculated on the full quaternionic carrier. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.reflection_inverts_quarter
theorem reflection_inverts_quarter (x : QuaternionicPhaseEmbedding.Vec) :
    reflection (anchorTransport iPhase (reflection x)) = anchorTransport iPhase⁻¹ x := by
  simp only [anchorTransport, iPhase_inverse_eq_neg]
  funext a
  fin_cases a <;> apply Quaternion.ext <;>
    simp [reflection, horizontalConjugation, conjugation, jUnit, iUnit,
      iPhase]

/-- The affine probe labels used in the exact scalar-kernel test. -/
-- Review role: SUPPORT | QuaternionicCompactPhaseAudit.imaginaryProbe
def imaginaryProbe : Fin 2 → ℂ := ![Complex.I / 2, 0]

-- Review role: SUPPORT | QuaternionicCompactPhaseAudit.realProbe
def realProbe : Fin 2 → ℂ := ![1 / 2, 0]

/-- Both labels are strictly interior; the obstruction is not a boundary
singularity or an inadmissible evaluation of the polynomial kernel. -/
-- Review role: BRIDGE | QuaternionicCompactPhaseAudit.probes_inside
theorem probes_inside :
    (∑ a, Complex.normSq (imaginaryProbe a)) < 1 ∧
      (∑ a, Complex.normSq (realProbe a)) < 1 := by
  norm_num [imaginaryProbe, realProbe, Fin.sum_univ_two, Complex.normSq_apply]

/-- Conjugation changes the actual compact cubic kernel by a nonzero exact
amount, despite preserving the real metric and vector-valued bracket. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.compact_kernel_defect
theorem compact_kernel_defect :
    kernel true 3 imaginaryProbe realProbe -
      kernel true 3 (fun a => star (imaginaryProbe a)) (fun a => star (realProbe a)) =
        (47 / 32 : ℂ) * Complex.I := by
  norm_num [kernel, overlap, imaginaryProbe, realProbe, Fin.sum_univ_two,
    pow_succ]
  simp only [map_ofNat]
  norm_num [pow_succ]
  ring_nf
  norm_num [pow_succ]
  ring

/-- The literal quaternionic norm-cubic has a different value on these SAME
interior probes. Its compact diagonal does not identify its complex restriction. -/
-- Review role: DIAGNOSTIC | QuaternionicCompactPhaseAudit.norm_cubic_probe_value
theorem norm_cubic_probe_value :
    QuaternionicCoordinateRestriction.compactKernel
      (complexVector imaginaryProbe) (complexVector realProbe) =
        (⟨17 / 16, 17 / 64, 0, 0⟩ : ℍ) := by
  apply Quaternion.ext <;>
    norm_num [QuaternionicCoordinateRestriction.compactKernel, complexVector,
      complexScalar, imaginaryProbe, realProbe, Fin.sum_univ_two, normSq_def']

/-- The norm-cubic constructor cannot supply the literal complex-cubic
restriction used below, even at this one pair of interior labels. -/
-- Review role: DIAGNOSTIC | QuaternionicCompactPhaseAudit.norm_cubic_probe_ne_complex_cubic
theorem norm_cubic_probe_ne_complex_cubic :
    QuaternionicCoordinateRestriction.compactKernel
      (complexVector imaginaryProbe) (complexVector realProbe) ≠
        complexScalar (kernel true 3 imaginaryProbe realProbe) := by
  rw [norm_cubic_probe_value]
  intro h
  have hr := congrArg (fun q : ℍ => q.re) h
  norm_num [complexScalar, kernel, overlap, imaginaryProbe, realProbe,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply, pow_succ] at hr

/-- No scalar kernel on the quaternionic carrier can retain this exact
compact restriction and this geometric symmetry simultaneously. No lift,
surjectivity of a slice chart, phase character, or decoder is assumed. -/
-- Review role: MAIN | QuaternionicCompactPhaseAudit.no_invariant_kernel_extension
theorem no_invariant_kernel_extension
    (K : QuaternionicPhaseEmbedding.Vec → QuaternionicPhaseEmbedding.Vec → ℂ)
    (hrestrict : ∀ z w, K (complexVector z) (complexVector w) = kernel true 3 z w)
    (hfixed : ∀ x y, K (reflection x) (reflection y) = K x y) : False := by
  have h := hfixed (complexVector imaginaryProbe) (complexVector realProbe)
  rw [reflection_slice, reflection_slice, hrestrict, hrestrict] at h
  have hd := compact_kernel_defect
  rw [h, sub_self] at hd
  have hi := congrArg Complex.im hd
  norm_num at hi

end Drk.FPL.QuaternionicCompactPhaseAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
