import Mathlib.Data.Complex.Basic

/-!
# Stage 5 CH2 Algebraic API

This file fixes the core API layer for the CH2 algebraic calculus.
It is intentionally independent of downstream application bridge files.

The purpose is modest but important: make the field-uniform layers,
primitive routes, and negative/null/positive interaction domains explicit.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

/-- The four scalar/geometric layers used by the CH2 algebraic calculus. -/
inductive CH2AlgebraicLayer where
  /-- Polynomial and rational Hermitian expressions over a field with
  involution. -/
  | starredProjective
  /-- Scale-stable null and chosen-polarity strata, used when no order is
  available. -/
  | polarityStratified
  /-- The analytic complex hyperbolic model over `C` with signature `(2,1)`. -/
  | analyticComplex
  /-- The finite Hermitian specialization over a quadratic finite-field
  extension. -/
  | finiteHermitian
deriving DecidableEq, Repr

/-- The three projective strata relevant to CH2.  Over `C`, `internalPoint`
means a negative line, `boundaryPoint` means a null line, and `externalPole`
means a positive polar line.  Over a general field with involution,
`externalPole` means the chosen anisotropic/pole stratum supplied by the
model. -/
inductive CH2ProjectiveStratum where
  | internalPoint
  | boundaryPoint
  | externalPole
deriving DecidableEq, Repr

/-- The primitive readout that is legal on a given pair domain. -/
inductive CH2PairPrimitive where
  | nonNullPairInvariant
  | boundaryPairing
  | interiorBoundaryKernel
  | interiorPoleIncidence
  | boundaryContactReadout
  | boundaryChainIncidence
  | polarSpread
deriving DecidableEq, Repr

/-- Algebraic primitive families tracked by the field-uniform API. -/
inductive CH2AlgebraicPrimitive where
  | algPairNumerator
  | algPairDenominator
  | algGramDeterminant
  | algTripleProduct
  | algCrossRatio
  | algBoundaryIncidence
  | analyticContactForm
  | analyticNormalizedKernel
  | finiteNormFiber
  | finiteUnitalIncidence
deriving DecidableEq, Repr

/-- Named API laws promoted from the manuscript layer. -/
inductive CH2FieldUniformAPILaw where
  | layerSeparation
  | pairWeightAgreement
  | tripleNormWeight
  | crossRatioEndpointCancellation
  | analyticSpecialization
  | finiteHermitianSpecialization
deriving DecidableEq, Repr

/-- Orthogonality is routed by projective pair domain. -/
inductive CH2OrthogonalityReadout where
  | nonNullQuadranceOne
  | interiorPoleGeodesicMembership
  | boundaryPoleChainMembership
  | boundaryPairNonorthogonal
  | polePairRelation
deriving DecidableEq, Repr

open CH2ProjectiveStratum CH2PairPrimitive

/-- The non-null pair invariant is legal exactly when neither entry is a
boundary/null point. -/
def pairQuadranceLegal : CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  | boundaryPoint, _ => False
  | _, boundaryPoint => False
  | _, _ => True

/-- Boundary primitives are required exactly when at least one entry is null. -/
def boundaryPrimitiveRequired
    (A B : CH2ProjectiveStratum) : Prop :=
  A = boundaryPoint ∨ B = boundaryPoint

def interiorBoundaryDomain
    (A B : CH2ProjectiveStratum) : Prop :=
  (A = internalPoint ∧ B = boundaryPoint) ∨
  (A = boundaryPoint ∧ B = internalPoint)

def interiorPoleDomain
    (A B : CH2ProjectiveStratum) : Prop :=
  (A = internalPoint ∧ B = externalPole) ∨
  (A = externalPole ∧ B = internalPoint)

def boundaryPoleDomain
    (A B : CH2ProjectiveStratum) : Prop :=
  (A = boundaryPoint ∧ B = externalPole) ∨
  (A = externalPole ∧ B = boundaryPoint)

def polePairDomain
    (A B : CH2ProjectiveStratum) : Prop :=
  A = externalPole ∧ B = externalPole

def boundaryPairDomain
    (A B : CH2ProjectiveStratum) : Prop :=
  A = boundaryPoint ∧ B = boundaryPoint

/-- Legal primitive relation for the six projective pair domains. -/
inductive LegalPairPrimitive :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> CH2PairPrimitive -> Prop
  | internal_internal :
      LegalPairPrimitive internalPoint internalPoint nonNullPairInvariant
  | internal_boundary_pairing :
      LegalPairPrimitive internalPoint boundaryPoint boundaryPairing
  | boundary_internal_pairing :
      LegalPairPrimitive boundaryPoint internalPoint boundaryPairing
  | internal_boundary_kernel :
      LegalPairPrimitive internalPoint boundaryPoint interiorBoundaryKernel
  | boundary_internal_kernel :
      LegalPairPrimitive boundaryPoint internalPoint interiorBoundaryKernel
  | internal_pole_pair :
      LegalPairPrimitive internalPoint externalPole nonNullPairInvariant
  | pole_internal_pair :
      LegalPairPrimitive externalPole internalPoint nonNullPairInvariant
  | internal_pole_incidence :
      LegalPairPrimitive internalPoint externalPole interiorPoleIncidence
  | pole_internal_incidence :
      LegalPairPrimitive externalPole internalPoint interiorPoleIncidence
  | boundary_boundary_pairing :
      LegalPairPrimitive boundaryPoint boundaryPoint boundaryPairing
  | boundary_boundary_contact :
      LegalPairPrimitive boundaryPoint boundaryPoint boundaryContactReadout
  | boundary_pole_incidence :
      LegalPairPrimitive boundaryPoint externalPole boundaryChainIncidence
  | pole_boundary_incidence :
      LegalPairPrimitive externalPole boundaryPoint boundaryChainIncidence
  | pole_pole_pair :
      LegalPairPrimitive externalPole externalPole nonNullPairInvariant
  | pole_pole_spread :
      LegalPairPrimitive externalPole externalPole polarSpread

/-- Field-uniform layer support relation for primitive families. -/
inductive LayerSupportsPrimitive :
    CH2AlgebraicLayer -> CH2AlgebraicPrimitive -> Prop where
  | starred_pairNumerator :
      LayerSupportsPrimitive .starredProjective .algPairNumerator
  | starred_pairDenominator :
      LayerSupportsPrimitive .starredProjective .algPairDenominator
  | starred_gramDeterminant :
      LayerSupportsPrimitive .starredProjective .algGramDeterminant
  | starred_tripleProduct :
      LayerSupportsPrimitive .starredProjective .algTripleProduct
  | starred_crossRatio :
      LayerSupportsPrimitive .starredProjective .algCrossRatio
  | polarity_boundaryIncidence :
      LayerSupportsPrimitive .polarityStratified .algBoundaryIncidence
  | analytic_contactForm :
      LayerSupportsPrimitive .analyticComplex .analyticContactForm
  | analytic_normalizedKernel :
      LayerSupportsPrimitive .analyticComplex .analyticNormalizedKernel
  | finite_normFiber :
      LayerSupportsPrimitive .finiteHermitian .finiteNormFiber
  | finite_unitalIncidence :
      LayerSupportsPrimitive .finiteHermitian .finiteUnitalIncidence

inductive SupportsAPILaw : CH2FieldUniformAPILaw -> Prop where
  | layerSeparation :
      SupportsAPILaw .layerSeparation
  | pairWeightAgreement :
      SupportsAPILaw .pairWeightAgreement
  | tripleNormWeight :
      SupportsAPILaw .tripleNormWeight
  | crossRatioEndpointCancellation :
      SupportsAPILaw .crossRatioEndpointCancellation
  | analyticSpecialization :
      SupportsAPILaw .analyticSpecialization
  | finiteHermitianSpecialization :
      SupportsAPILaw .finiteHermitianSpecialization

/-- Reusable API object for legal pair-domain routing. -/
structure CH2StrataInteractionAPI where
  nonNullPairDomain :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  boundaryPrimitiveDomain :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  interiorBoundary :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  interiorPole :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  boundaryPole :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  polePair :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  boundaryPair :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> Prop
  legalPrimitive :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> CH2PairPrimitive -> Prop
  pairInvariantDomainLaw :
    ∀ A B, nonNullPairDomain A B ↔ pairQuadranceLegal A B
  boundaryPrimitiveLaw :
    ∀ A B, boundaryPrimitiveDomain A B ↔ boundaryPrimitiveRequired A B

def standardStrataInteractionAPI : CH2StrataInteractionAPI where
  nonNullPairDomain := pairQuadranceLegal
  boundaryPrimitiveDomain := boundaryPrimitiveRequired
  interiorBoundary := interiorBoundaryDomain
  interiorPole := interiorPoleDomain
  boundaryPole := boundaryPoleDomain
  polePair := polePairDomain
  boundaryPair := boundaryPairDomain
  legalPrimitive := LegalPairPrimitive
  pairInvariantDomainLaw := by
    intro A B
    rfl
  boundaryPrimitiveLaw := by
    intro A B
    rfl

def orthogonalityReadout :
    CH2ProjectiveStratum -> CH2ProjectiveStratum -> CH2OrthogonalityReadout
  | internalPoint, internalPoint => .nonNullQuadranceOne
  | internalPoint, externalPole => .interiorPoleGeodesicMembership
  | externalPole, internalPoint => .interiorPoleGeodesicMembership
  | boundaryPoint, externalPole => .boundaryPoleChainMembership
  | externalPole, boundaryPoint => .boundaryPoleChainMembership
  | boundaryPoint, boundaryPoint => .boundaryPairNonorthogonal
  | externalPole, externalPole => .polePairRelation
  | internalPoint, boundaryPoint => .boundaryPairNonorthogonal
  | boundaryPoint, internalPoint => .boundaryPairNonorthogonal

theorem pairQuadranceLegal_iff_no_boundary
    (A B : CH2ProjectiveStratum) :
    pairQuadranceLegal A B ↔
      A ≠ boundaryPoint ∧ B ≠ boundaryPoint := by
  cases A <;> cases B <;> simp [pairQuadranceLegal]

theorem boundaryPrimitiveRequired_iff_not_pairQuadranceLegal
    (A B : CH2ProjectiveStratum) :
    boundaryPrimitiveRequired A B ↔ ¬ pairQuadranceLegal A B := by
  cases A <;> cases B <;>
    simp [boundaryPrimitiveRequired, pairQuadranceLegal]

theorem legal_nonNullPairInvariant_implies_pairQuadranceLegal
    {A B : CH2ProjectiveStratum}
    (h : LegalPairPrimitive A B nonNullPairInvariant) :
    pairQuadranceLegal A B := by
  cases h <;> simp [pairQuadranceLegal]

theorem legal_boundaryChainIncidence_requires_boundary
    {A B : CH2ProjectiveStratum}
    (h : LegalPairPrimitive A B boundaryChainIncidence) :
    boundaryPrimitiveRequired A B := by
  cases h <;> simp [boundaryPrimitiveRequired]

theorem legal_boundaryContactReadout_requires_boundary
    {A B : CH2ProjectiveStratum}
    (h : LegalPairPrimitive A B boundaryContactReadout) :
    boundaryPrimitiveRequired A B := by
  cases h
  simp [boundaryPrimitiveRequired]

theorem standardAPI_pairInvariantDomainLaw
    (A B : CH2ProjectiveStratum) :
    standardStrataInteractionAPI.nonNullPairDomain A B ↔
      pairQuadranceLegal A B :=
  standardStrataInteractionAPI.pairInvariantDomainLaw A B

theorem standardAPI_boundaryPrimitiveLaw
    (A B : CH2ProjectiveStratum) :
    standardStrataInteractionAPI.boundaryPrimitiveDomain A B ↔
      boundaryPrimitiveRequired A B :=
  standardStrataInteractionAPI.boundaryPrimitiveLaw A B

theorem api_has_pairWeightAgreement :
    SupportsAPILaw .pairWeightAgreement :=
  SupportsAPILaw.pairWeightAgreement

theorem api_has_tripleNormWeight :
    SupportsAPILaw .tripleNormWeight :=
  SupportsAPILaw.tripleNormWeight

theorem api_has_crossRatioEndpointCancellation :
    SupportsAPILaw .crossRatioEndpointCancellation :=
  SupportsAPILaw.crossRatioEndpointCancellation

theorem orthogonality_boundaryPole :
    orthogonalityReadout boundaryPoint externalPole =
      .boundaryPoleChainMembership := rfl

theorem orthogonality_poleBoundary :
    orthogonalityReadout externalPole boundaryPoint =
      .boundaryPoleChainMembership := rfl

theorem orthogonality_nonNull :
    orthogonalityReadout internalPoint internalPoint =
      .nonNullQuadranceOne := rfl

end UniversalHermitianClosureGeometryCH2
end Drk
