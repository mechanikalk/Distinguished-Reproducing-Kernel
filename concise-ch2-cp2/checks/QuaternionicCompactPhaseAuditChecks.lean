import Drk.Papers.NoFreeParameters.QuaternionicCompactPhaseAudit

noncomputable section
open Drk.FPL QuaternionicCompactPhaseAudit QuaternionicPhaseEmbedding
open QuaternionicPhaseCharacter QuaternionicBoundaryObstruction KernelJetCarrier

-- A full real metric/bracket symmetry exists and preserves the chosen slice.
-- Its failure concerns the literal complex scalar kernel, not these identities.
example (x y : QuaternionicPhaseEmbedding.Vec) :
    horizontalGram (reflection x) (reflection y) = horizontalGram x y ∧
      reflection (reflection x) = x :=
  ⟨reflection_gram x y, reflection_involutive x⟩

-- The source quarter is exactly the existing actual input, with its inverse
-- relation calculated on the larger real quaternionic carrier.
example (z : Fin 2 → ℂ) :
    reflection (anchorTransport iPhase (reflection (complexVector z))) =
      anchorTransport iPhase⁻¹ (complexVector z) :=
  reflection_inverts_quarter _

-- Both evaluations are legitimate interior probes with distinct phases.
example : kernel true 3 imaginaryProbe realProbe =
      (13 / 16 : ℂ) + (47 / 64 : ℂ) * Complex.I ∧
    kernel true 3 (fun a => star (imaginaryProbe a)) (fun a => star (realProbe a)) =
      (13 / 16 : ℂ) - (47 / 64 : ℂ) * Complex.I := by
  constructor <;> apply Complex.ext <;>
    norm_num [kernel, overlap, imaginaryProbe, realProbe, Fin.sum_univ_two,
      Complex.star_def, map_ofNat, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_succ]

-- The contradiction needs no onto chart or candidate finite matrix lift.
example (K : QuaternionicPhaseEmbedding.Vec → QuaternionicPhaseEmbedding.Vec → ℂ)
    (hK : ∀ z w, K (complexVector z) (complexVector w) = kernel true 3 z w)
    (hB : ∀ x y, K (reflection x) (reflection y) = K x y) : False :=
  no_invariant_kernel_extension K hK hB

-- The actual norm-cubic uses the identical embedded labels but cannot supply
-- the complex-cubic restriction premise of the extension obstruction.
example : QuaternionicCoordinateRestriction.compactKernel
      (complexVector imaginaryProbe) (complexVector realProbe) =
        (⟨17 / 16, 17 / 64, 0, 0⟩ : Quaternion ℝ) ∧
    QuaternionicCoordinateRestriction.compactKernel
      (complexVector imaginaryProbe) (complexVector realProbe) ≠
        complexScalar (kernel true 3 imaginaryProbe realProbe) :=
  ⟨norm_cubic_probe_value, norm_cubic_probe_ne_complex_cubic⟩

example : ¬ ∀ z w : Fin 2 → ℂ,
    QuaternionicCoordinateRestriction.compactKernel (complexVector z) (complexVector w) =
      complexScalar (kernel true 3 z w) := by
  intro h
  exact norm_cubic_probe_ne_complex_cubic (h imaginaryProbe realProbe)

#print axioms reflection_gram
#print axioms reflection_bracket
#print axioms reflection_involutive
#print axioms reflection_slice
#print axioms quarter_slice
#print axioms reflection_inverts_quarter
#print axioms probes_inside
#print axioms compact_kernel_defect
#print axioms norm_cubic_probe_value
#print axioms norm_cubic_probe_ne_complex_cubic
#print axioms no_invariant_kernel_extension
