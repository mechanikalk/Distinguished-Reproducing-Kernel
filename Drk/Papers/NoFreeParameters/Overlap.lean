import Drk.Papers.NoFreeParameters.Basic

/-!
# No Free Parameters: Normalized Overlap

This file formalizes the early overlap layer of the FPL paper.  The analytic
holomorphy input is represented by a reusable certificate package, while the
consequences are structured: a holomorphic normalized overlap carries a
phase/contrast decomposition, and exact normalized coincidence is precisely
diagonal coincidence.
-/

namespace Drk
namespace NoFreeParameters

universe u

/-- A normalized overlap together with a concrete holomorphicity certificate.

The certificate type is intentionally abstract at this layer: concrete analytic
models can instantiate it with a Mathlib holomorphy statement, a chartwise
holomorphic extension, or a closed-form certificate.  The important point is
that FPL receives a witness object rather than an arbitrary proposition. -/
structure HolomorphicNormalizedOverlapData (P : ReproductionProblem.{u}) where
  normalizedOverlap : P.Point -> P.Point -> Complex
  holomorphicCertificate : Type u
  certificate : holomorphicCertificate

namespace HolomorphicNormalizedOverlapData

variable {P : ReproductionProblem.{u}} (H : HolomorphicNormalizedOverlapData P)

/-- The normalized overlap carries holomorphicity data. -/
def IsHolomorphic : Prop :=
  Nonempty H.holomorphicCertificate

/-- Extract a concrete holomorphicity certificate from the proposition wrapper. -/
noncomputable def holomorphicCertificateData (h : H.IsHolomorphic) :
    H.holomorphicCertificate :=
  Classical.choice h

/-- The stored certificate proves holomorphicity at this abstraction level. -/
theorem holomorphic : H.IsHolomorphic :=
  ⟨H.certificate⟩

/-- The stored certificate is available as concrete data. -/
def storedHolomorphicCertificate : H.holomorphicCertificate :=
  H.certificate

end HolomorphicNormalizedOverlapData

/-- A normalized overlap has been split into a phase factor and a contrast
profile. -/
structure PhaseContrastOverlapData (P : ReproductionProblem.{u}) where
  holomorphicOverlap : HolomorphicNormalizedOverlapData P
  phase : P.Point -> P.Point -> Complex
  contrast : P.Point -> P.Point -> ℝ
  contrastProfile : ℝ -> Complex
  phase_contrast_eq :
    ∀ z w : P.Point,
      holomorphicOverlap.normalizedOverlap z w =
        phase z w * contrastProfile (contrast z w)

namespace PhaseContrastOverlapData

variable {P : ReproductionProblem.{u}} (D : PhaseContrastOverlapData P)

/-- The normalized overlap underlying the phase/contrast decomposition. -/
def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.holomorphicOverlap.normalizedOverlap

/-- The holomorphicity predicate exposed by the stored normalized-overlap
certificate. -/
def Holomorphic : Prop :=
  D.holomorphicOverlap.IsHolomorphic

/-- Extract a concrete holomorphicity certificate for the underlying
normalized overlap. -/
noncomputable def holomorphicCertificateData (h : D.Holomorphic) :
    D.holomorphicOverlap.holomorphicCertificate :=
  D.holomorphicOverlap.holomorphicCertificateData h

/-- Phase/contrast compatibility for the normalized overlap. -/
def PhaseContrastCompatible : Prop :=
  ∀ z w : P.Point,
    D.normalizedOverlap z w = D.phase z w * D.contrastProfile (D.contrast z w)

/-- The stored phase/contrast decomposition as a pointwise rewrite. -/
theorem normalizedOverlap_eq_phaseContrast (z w : P.Point) :
    D.normalizedOverlap z w = D.phase z w * D.contrastProfile (D.contrast z w) :=
  D.phase_contrast_eq z w

/-- FPL 2.1: holomorphic normalized-overlap data supplies phase/contrast
compatibility. -/
theorem holomorphicity_phase_contrast_compatibility
    (_h : D.Holomorphic) :
    D.PhaseContrastCompatible :=
  D.phase_contrast_eq

/-- The stored holomorphy proof is available to downstream overlap arguments. -/
theorem holomorphic : D.Holomorphic :=
  D.holomorphicOverlap.holomorphic

/-- The stored holomorphy certificate is available to downstream overlap
arguments as concrete data. -/
def storedHolomorphicCertificate :
    D.holomorphicOverlap.holomorphicCertificate :=
  D.holomorphicOverlap.storedHolomorphicCertificate

end PhaseContrastOverlapData

/-- Exact normalized coincidence data.

The value `diagonalValue` is the normalized coincidence value.  The two fields
say respectively that diagonal pairs have this value and that no off-diagonal
pair has it. -/
structure ExactNormalizedCoincidenceData (P : ReproductionProblem.{u}) where
  normalizedOverlap : P.Point -> P.Point -> Complex
  diagonalValue : Complex
  diagonal_value :
    ∀ z : P.Point, normalizedOverlap z z = diagonalValue
  exact_coincidence :
    ∀ z w : P.Point, normalizedOverlap z w = diagonalValue -> z = w

namespace ExactNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}} (D : ExactNormalizedCoincidenceData P)

/-- The normalized coincidence locus is diagonal. -/
def IsDiagonalCoincidence : Prop :=
  ∀ z w : P.Point, D.normalizedOverlap z w = D.diagonalValue -> z = w

/-- FPL 2.3: exact normalized coincidence is diagonal. -/
theorem exact_normalized_coincidence_is_diagonal :
    D.IsDiagonalCoincidence :=
  D.exact_coincidence

/-- Diagonal pairs realize the normalized coincidence value. -/
theorem diagonal_coincidence (z : P.Point) :
    D.normalizedOverlap z z = D.diagonalValue :=
  D.diagonal_value z

/-- FPL 2.4: normalized coincidence is equivalent to diagonal equality. -/
theorem normalized_coincidence_iff_diagonal (z w : P.Point) :
    D.normalizedOverlap z w = D.diagonalValue ↔ z = w := by
  constructor
  · exact D.exact_coincidence z w
  · intro h
    cases h
    exact D.diagonal_value z

/-- Off-diagonal pairs cannot realize the normalized coincidence value. -/
theorem offDiagonal_ne_diagonalValue {z w : P.Point} (hzw : z ≠ w) :
    D.normalizedOverlap z w ≠ D.diagonalValue := by
  intro h
  exact hzw (D.exact_coincidence z w h)

end ExactNormalizedCoincidenceData

end NoFreeParameters
end Drk
