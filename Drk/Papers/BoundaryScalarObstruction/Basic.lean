import Drk.Papers.Common.Reproduction

/-!
# Boundary Scalar-Obstruction Rigidity

This file formalizes the logical skeleton of the companion paper "Boundary
Scalar-Obstruction Rigidity and the Selection of the Bergman Power-Law Class".

The analytic input is represented by explicit angular witnesses.  A purely
scalar boundary obstruction means every surviving boundary/contact angular
factor is radial.  A nonconstant off-diagonal deformation factor supplies a
pair of equal-radius boundary points with unequal values, hence a nonradial
angular witness.  This contradicts pure scalarity.
-/

namespace Drk
namespace BoundaryScalarObstruction

universe u v

/-- A function is radial with respect to a chosen radius map when equal-radius
points have equal values. -/
def RadialOn {α : Type u} {ρ : Type v} (radius : α -> ρ)
    (value : α -> Complex) : Prop :=
  ∀ x y : α, radius x = radius y -> value x = value y

/-- A concrete witness that a boundary/contact factor is not radial. -/
structure NonRadialWitness {α : Type u} {ρ : Type v}
    (radius : α -> ρ) (value : α -> Complex) where
  first : α
  second : α
  same_radius : radius first = radius second
  value_ne : value first ≠ value second

namespace NonRadialWitness

variable {α : Type u} {ρ : Type v} {radius : α -> ρ}
    {value : α -> Complex}

/-- A nonradial witness contradicts radiality. -/
theorem not_radial (W : NonRadialWitness radius value) :
    ¬ RadialOn radius value := by
  intro hradial
  exact W.value_ne (hradial W.first W.second W.same_radius)

end NonRadialWitness

/-- Boundary angular data that may survive after the radial cutoff extraction.

The type `point` models the boundary/contact variable.  The `radius` field
records the radial equivalence relation used to test whether angular data is
purely radial, and `factor` is the surviving angular factor. -/
structure BoundaryAngularData (_P : ReproductionProblem) where
  point : Type u
  radiusType : Type v
  radius : point -> radiusType
  factor : point -> Complex

namespace BoundaryAngularData

variable {P : ReproductionProblem} (A : BoundaryAngularData P)

/-- The angular data is radial. -/
def IsRadial : Prop :=
  RadialOn A.radius A.factor

/-- The angular data has an explicit nonradial witness. -/
def HasNonRadialWitness : Prop :=
  Nonempty (NonRadialWitness A.radius A.factor)

/-- Extract the explicit nonradial witness from angular data. -/
noncomputable def nonRadialWitness (h : A.HasNonRadialWitness) :
    NonRadialWitness A.radius A.factor :=
  Classical.choice h

/-- Promote a concrete nonradial angular witness to the proposition-level
package. -/
theorem hasNonRadialWitness_of_witness
    (W : NonRadialWitness A.radius A.factor) :
    A.HasNonRadialWitness :=
  ⟨W⟩

/-- A witness to nonradial angular data rules out radiality. -/
theorem not_radial_of_witness (h : A.HasNonRadialWitness) :
    ¬ A.IsRadial :=
  (A.nonRadialWitness h).not_radial

end BoundaryAngularData

/-- Structured data identifying the standard boundary contact-volume
normalization.

The current formalization keeps the differential form abstract, but it records
a concrete boundary carrier, a volume density, and a positive total volume
instead of using an arbitrary proposition. -/
structure StandardContactVolumeData (_P : ReproductionProblem.{u}) where
  boundaryCarrier : Type u
  volumeDensity : boundaryCarrier -> ℝ
  totalVolume : ℝ
  totalVolume_pos : 0 < totalVolume

namespace StandardContactVolumeData

variable {P : ReproductionProblem.{u}} (S : StandardContactVolumeData P)

/-- The standard contact volume has nonzero total volume. -/
theorem totalVolume_ne_zero : S.totalVolume ≠ 0 :=
  ne_of_gt S.totalVolume_pos

end StandardContactVolumeData

/-- The normalization data for a boundary/contact-volume residue.

The coefficient is the scalar boundary weight left by the radial cutoff
calculation.  The nonzero proof records that the residue really contributes at
leading order, and `standardContactVolume` carries the analytic identification
with the standard contact-volume class. -/
structure BoundaryContactVolumeNormalization (P : ReproductionProblem.{u}) where
  coefficient : Complex
  coefficient_ne_zero : coefficient ≠ 0
  standardContactVolume : StandardContactVolumeData P

namespace BoundaryContactVolumeNormalization

variable {P : ReproductionProblem.{u}} (N : BoundaryContactVolumeNormalization P)

/-- The contact-volume normalization is standard. -/
def IsStandard (_N : BoundaryContactVolumeNormalization P) : Prop :=
  Nonempty (StandardContactVolumeData P)

/-- A contact-volume normalization is standard because it contains standard
contact-volume data. -/
theorem isStandard : N.IsStandard :=
  ⟨N.standardContactVolume⟩

/-- The stored standard contact-volume data is available directly, without
reopening the proposition-level standardness wrapper. -/
def storedStandardContactVolumeData : StandardContactVolumeData P :=
  N.standardContactVolume

/-- The stored standard contact-volume data is definitionally the normalization
field. -/
@[simp]
theorem storedStandardContactVolumeData_eq :
    N.storedStandardContactVolumeData = N.standardContactVolume :=
  rfl

/-- Extract standard contact-volume data from the standardness package. -/
noncomputable def standardContactVolumeData (h : N.IsStandard) :
    StandardContactVolumeData P :=
  Classical.choice h

/-- The stored standard contact volume has nonzero total volume. -/
theorem storedStandardContactVolumeData_totalVolume_ne_zero :
    N.storedStandardContactVolumeData.totalVolume ≠ 0 :=
  N.storedStandardContactVolumeData.totalVolume_ne_zero

/-- Access the nonzero leading boundary coefficient. -/
theorem coefficient_ne_zero' : N.coefficient ≠ 0 :=
  N.coefficient_ne_zero

end BoundaryContactVolumeNormalization

/-- A boundary/contact residue together with the angular datum it leaves after
radial cutoff extraction and the contact-volume normalization supplied by the
analytic boundary calculation. -/
structure BoundaryContactResidue (P : ReproductionProblem) where
  angularData : BoundaryAngularData.{u, v} P
  contactVolume : BoundaryContactVolumeNormalization P

namespace BoundaryContactResidue

variable {P : ReproductionProblem} (R : BoundaryContactResidue P)

/-- A boundary/contact residue is scalar precisely when its surviving angular
datum is radial. -/
def IsScalar : Prop :=
  R.angularData.IsRadial

/-- A contact residue carries explicit non-radial angular information. -/
def HasNonRadialWitness : Prop :=
  R.angularData.HasNonRadialWitness

/-- A contact residue has standard contact volume when its normalization is
standard. -/
def HasStandardContactVolume : Prop :=
  R.contactVolume.IsStandard

/-- Extract the non-radial angular witness carried by a contact residue. -/
noncomputable def nonRadialWitness (h : R.HasNonRadialWitness) :
    NonRadialWitness R.angularData.radius R.angularData.factor :=
  R.angularData.nonRadialWitness h

/-- Promote a concrete non-radial angular witness to the contact-residue
wrapper. -/
theorem hasNonRadialWitness_of_witness
    (W : NonRadialWitness R.angularData.radius R.angularData.factor) :
    R.HasNonRadialWitness :=
  R.angularData.hasNonRadialWitness_of_witness W

/-- A contact residue has standard contact volume because its normalization
stores standard contact-volume data. -/
theorem hasStandardContactVolume :
    R.HasStandardContactVolume :=
  R.contactVolume.isStandard

/-- Extract standard contact-volume data carried by a contact residue. -/
noncomputable def standardContactVolumeData (h : R.HasStandardContactVolume) :
    StandardContactVolumeData P :=
  R.contactVolume.standardContactVolumeData h

/-- The stored standard contact-volume data carried by a contact residue. -/
def storedStandardContactVolumeData : StandardContactVolumeData P :=
  R.contactVolume.storedStandardContactVolumeData

/-- The stored standard contact-volume data in a contact residue has nonzero
total volume. -/
theorem storedStandardContactVolumeData_totalVolume_ne_zero :
    R.storedStandardContactVolumeData.totalVolume ≠ 0 :=
  R.contactVolume.storedStandardContactVolumeData_totalVolume_ne_zero

/-- Access the nonzero leading boundary coefficient of a contact residue. -/
theorem contactVolume_coefficient_ne_zero :
    R.contactVolume.coefficient ≠ 0 :=
  R.contactVolume.coefficient_ne_zero'

/-- A non-radial angular witness contradicts scalarity of the contact residue. -/
theorem not_scalar_of_witness (h : R.HasNonRadialWitness) :
    ¬ R.IsScalar :=
  R.angularData.not_radial_of_witness h

end BoundaryContactResidue

/-- Boundary obstruction is scalar-only: every boundary/contact residue left by
the boundary extraction is scalar, so no angular data remains in the residue. -/
def PurelyScalarBoundaryObstruction (P : ReproductionProblem) : Prop :=
  ∀ R : BoundaryContactResidue.{u, v} P, R.IsScalar

/-- An off-diagonal boundary deformation factor, such as the paper's
`L_{z,w}(·)`. -/
structure BoundaryDeformationFactor (_P : ReproductionProblem) where
  point : Type u
  radiusType : Type v
  radius : point -> radiusType
  value : point -> Complex

namespace BoundaryDeformationFactor

variable {P : ReproductionProblem} (L : BoundaryDeformationFactor P)

/-- The deformation factor is radial in the boundary/contact variable. -/
def IsRadial : Prop :=
  RadialOn L.radius L.value

/-- The deformation factor is non-radial in the boundary/contact variable. -/
def IsNonRadial : Prop :=
  Nonempty (NonRadialWitness L.radius L.value)

/-- A paper-facing witness for nonconstant off-diagonal deformation along one
radius fiber.

This is stronger than ordinary nonconstancy of `L.value`: the two boundary
points must have the same radius, matching the paper's equal-norm
off-diagonal comparison. -/
structure FiberwiseNonconstantWitness where
  first : L.point
  second : L.point
  same_radius : L.radius first = L.radius second
  value_ne : L.value first ≠ L.value second

/-- The deformation factor is nonconstant along a radius fiber. -/
def IsFiberwiseNonconstant : Prop :=
  Nonempty L.FiberwiseNonconstantWitness

/-- Promote a concrete non-radial witness for the deformation factor to the
proposition-level wrapper. -/
theorem isNonRadial_of_witness (W : NonRadialWitness L.radius L.value) :
    L.IsNonRadial :=
  ⟨W⟩

/-- A concrete non-radial witness rules out radiality of the deformation
factor. -/
theorem not_radial_of_witness (W : NonRadialWitness L.radius L.value) :
    ¬ L.IsRadial :=
  W.not_radial

/-- Promote a concrete fiberwise nonconstancy witness to the proposition-level
wrapper. -/
theorem isFiberwiseNonconstant_of_witness
    (W : L.FiberwiseNonconstantWitness) :
    L.IsFiberwiseNonconstant :=
  ⟨W⟩

/-- Extract a non-radial witness from a non-radial deformation factor. -/
noncomputable def nonRadialWitness (h : L.IsNonRadial) :
    NonRadialWitness L.radius L.value :=
  Classical.choice h

/-- Extract a fiberwise nonconstancy witness from the proposition wrapper. -/
noncomputable def fiberwiseNonconstantWitness (h : L.IsFiberwiseNonconstant) :
    L.FiberwiseNonconstantWitness :=
  Classical.choice h

/-- A non-radial deformation factor is not radial. -/
theorem not_radial_of_nonradial (h : L.IsNonRadial) : ¬ L.IsRadial :=
  (L.nonRadialWitness h).not_radial

/-- The two-axis boundary frame used in the paper's off-diagonal comparison.

It records two named boundary/contact points with the same radius.  The
separating value inequality is kept as a separate hypothesis, since different
deformation factors may or may not separate a given frame. -/
structure TwoAxisBoundaryFrame where
  axisOne : L.point
  axisTwo : L.point
  same_radius : L.radius axisOne = L.radius axisTwo

namespace TwoAxisBoundaryFrame

variable {L} (F : L.TwoAxisBoundaryFrame)

/-- The deformation factor separates the two axes of this frame. -/
def ValuesSeparate : Prop :=
  L.value F.axisOne ≠ L.value F.axisTwo

/-- A two-axis frame with separated values is a fiberwise nonconstancy witness. -/
def toFiberwiseNonconstantWitness (h : F.ValuesSeparate) :
    L.FiberwiseNonconstantWitness where
  first := F.axisOne
  second := F.axisTwo
  same_radius := F.same_radius
  value_ne := h

/-- A two-axis frame with separated values is directly a non-radial witness. -/
def toNonRadialWitness (h : F.ValuesSeparate) :
    NonRadialWitness L.radius L.value where
  first := F.axisOne
  second := F.axisTwo
  same_radius := F.same_radius
  value_ne := h

/-- A two-axis frame with separated values makes the deformation factor
fiberwise nonconstant. -/
theorem isFiberwiseNonconstant_of_valuesSeparate (h : F.ValuesSeparate) :
    L.IsFiberwiseNonconstant :=
  L.isFiberwiseNonconstant_of_witness (F.toFiberwiseNonconstantWitness h)

/-- A two-axis frame with separated values gives the non-radial witness needed
for BSO.3. -/
theorem isNonRadial_of_valuesSeparate (h : F.ValuesSeparate) :
    L.IsNonRadial :=
  L.isNonRadial_of_witness (F.toNonRadialWitness h)

/-- A two-axis frame with separated values directly rules out radiality. -/
theorem not_radial_of_valuesSeparate (h : F.ValuesSeparate) :
    ¬ L.IsRadial :=
  L.not_radial_of_witness (F.toNonRadialWitness h)

end TwoAxisBoundaryFrame

namespace FiberwiseNonconstantWitness

variable {L}

/-- Convert the paper-facing equal-radius nonconstancy witness into the generic
non-radial witness. -/
def toNonRadialWitness (W : L.FiberwiseNonconstantWitness) :
    NonRadialWitness L.radius L.value where
  first := W.first
  second := W.second
  same_radius := W.same_radius
  value_ne := W.value_ne

/-- A fiberwise nonconstancy witness gives the proposition-level non-radiality
package without reopening an existential wrapper. -/
theorem toIsNonRadial (W : L.FiberwiseNonconstantWitness) :
    L.IsNonRadial :=
  L.isNonRadial_of_witness W.toNonRadialWitness

/-- A fiberwise nonconstancy witness directly contradicts radiality. -/
theorem not_radial (W : L.FiberwiseNonconstantWitness) :
    ¬ L.IsRadial :=
  L.not_radial_of_witness W.toNonRadialWitness

end FiberwiseNonconstantWitness

/-- Constructor for BSO.3: two equal-radius boundary points with unequal
deformation values give a non-radial deformation witness. -/
theorem nonconstant_deformation_has_nonradial_witness
    (h : L.IsFiberwiseNonconstant) : L.IsNonRadial := by
  rcases h with ⟨W⟩
  exact W.toIsNonRadial

/-- Pointwise constructor for BSO.3 from the equal-radius off-diagonal pair
used in the paper. -/
theorem nonconstant_deformation_has_nonradial_witness_of_pair
    (first second : L.point) (hsame : L.radius first = L.radius second)
    (hne : L.value first ≠ L.value second) : L.IsNonRadial :=
  L.nonconstant_deformation_has_nonradial_witness
    ⟨{ first := first, second := second, same_radius := hsame, value_ne := hne }⟩

/-- Fiberwise nonconstancy is exactly non-radiality at this abstraction level. -/
theorem isFiberwiseNonconstant_iff_isNonRadial :
    L.IsFiberwiseNonconstant ↔ L.IsNonRadial := by
  constructor
  · exact L.nonconstant_deformation_has_nonradial_witness
  · intro h
    rcases h with ⟨W⟩
    exact ⟨{ first := W.first
             second := W.second
             same_radius := W.same_radius
             value_ne := W.value_ne }⟩

end BoundaryDeformationFactor

/-- Holomorphic boundary regularity data tied to a concrete boundary value
function.

Concrete files can instantiate the certificate with a Mathlib holomorphy
statement, a closed-form coordinate identity, or a chartwise analytic
extension. -/
structure BoundaryHolomorphicData (point : Type u) where
  value : point -> Complex
  holomorphicCertificate : Type u
  certificate : holomorphicCertificate

namespace BoundaryHolomorphicData

variable {point : Type u} (H : BoundaryHolomorphicData point)

/-- The boundary value function carries holomorphic regularity data. -/
def IsHolomorphic : Prop :=
  Nonempty H.holomorphicCertificate

/-- Extract a concrete holomorphicity certificate from the proposition wrapper. -/
noncomputable def holomorphicCertificateData (h : H.IsHolomorphic) :
    H.holomorphicCertificate :=
  Classical.choice h

/-- The stored certificate proves holomorphic boundary regularity at this
abstraction level. -/
theorem holomorphic : H.IsHolomorphic :=
  ⟨H.certificate⟩

/-- The stored boundary holomorphicity certificate is available as data. -/
def storedHolomorphicCertificate : H.holomorphicCertificate :=
  H.certificate

end BoundaryHolomorphicData

/-- A holomorphic boundary deformation together with the paper's two-axis
nonconstancy data.

The field `holomorphicData` is a reusable certificate tied to the deformation
factor's boundary value function.  The field `valuesSeparate` records the
nonconstant two-axis comparison used in BSO.3. -/
structure HolomorphicBoundaryDeformation (P : ReproductionProblem) where
  factor : BoundaryDeformationFactor.{u, v} P
  holomorphicData : BoundaryHolomorphicData factor.point
  holomorphic_value_eq : holomorphicData.value = factor.value
  twoAxisFrame : factor.TwoAxisBoundaryFrame
  valuesSeparate : twoAxisFrame.ValuesSeparate

namespace HolomorphicBoundaryDeformation

variable {P : ReproductionProblem} (H : HolomorphicBoundaryDeformation.{u, v} P)

/-- Boundary regularity exposed as a proposition for downstream arguments. -/
def HolomorphicOnBoundary : Prop :=
  H.holomorphicData.IsHolomorphic

/-- A holomorphic boundary deformation is regular on the boundary in the
certified analytic sense. -/
theorem holomorphic_boundary_regular : H.HolomorphicOnBoundary :=
  H.holomorphicData.holomorphic

/-- Extract a concrete boundary holomorphicity certificate from the proposition
wrapper. -/
noncomputable def holomorphicCertificateData (h : H.HolomorphicOnBoundary) :
    H.holomorphicData.holomorphicCertificate :=
  H.holomorphicData.holomorphicCertificateData h

/-- The stored boundary holomorphicity certificate is available as concrete
data. -/
def storedHolomorphicCertificate :
    H.holomorphicData.holomorphicCertificate :=
  H.holomorphicData.storedHolomorphicCertificate

/-- The two-axis comparison attached to a holomorphic boundary deformation
separates the two frame values. -/
theorem twoAxis_valuesSeparate : H.twoAxisFrame.ValuesSeparate :=
  H.valuesSeparate

/-- The paper's two-axis comparison as a concrete fiberwise nonconstancy
witness, without reopening the proposition-level wrapper. -/
def fiberwiseNonconstantWitness :
    H.factor.FiberwiseNonconstantWitness :=
  H.twoAxisFrame.toFiberwiseNonconstantWitness H.valuesSeparate

/-- The paper's two-axis comparison as a concrete non-radial witness, without
reopening the proposition-level wrapper. -/
def nonRadialWitness :
    NonRadialWitness H.factor.radius H.factor.value :=
  H.twoAxisFrame.toNonRadialWitness H.valuesSeparate

/-- The concrete non-radial witness uses the first point of the stored
two-axis frame. -/
@[simp]
theorem nonRadialWitness_first :
    H.nonRadialWitness.first = H.twoAxisFrame.axisOne :=
  rfl

/-- The concrete non-radial witness uses the second point of the stored
two-axis frame. -/
@[simp]
theorem nonRadialWitness_second :
    H.nonRadialWitness.second = H.twoAxisFrame.axisTwo :=
  rfl

/-- The concrete non-radial witness retains the equal-radius relation. -/
theorem nonRadialWitness_same_radius :
    H.factor.radius H.nonRadialWitness.first =
      H.factor.radius H.nonRadialWitness.second :=
  H.nonRadialWitness.same_radius

/-- The concrete non-radial witness retains the separated-value relation. -/
theorem nonRadialWitness_value_ne :
    H.factor.value H.nonRadialWitness.first ≠
      H.factor.value H.nonRadialWitness.second :=
  H.nonRadialWitness.value_ne

/-- The paper's nonconstant holomorphic deformation data produces a fiberwise
nonconstancy witness. -/
theorem isFiberwiseNonconstant :
    H.factor.IsFiberwiseNonconstant :=
  H.factor.isFiberwiseNonconstant_of_witness H.fiberwiseNonconstantWitness

/-- The paper's nonconstant holomorphic deformation data gives non-radiality. -/
theorem isNonRadial :
    H.factor.IsNonRadial :=
  H.factor.isNonRadial_of_witness H.nonRadialWitness

/-- The paper's nonconstant holomorphic deformation data rules out radiality. -/
theorem not_radial :
    ¬ H.factor.IsRadial :=
  H.factor.not_radial_of_witness H.nonRadialWitness

end HolomorphicBoundaryDeformation

namespace BoundaryDeformationFactor

variable {P : ReproductionProblem} (L : BoundaryDeformationFactor P)

/-- Forget a deformation factor to the boundary angular datum that it
contributes to the residue. -/
def toBoundaryAngularData : BoundaryAngularData P where
  point := L.point
  radiusType := L.radiusType
  radius := L.radius
  factor := L.value

/-- BSO.3: an explicit equal-radius unequal-value witness proves off-diagonal
nonradiality of the deformation factor. -/
theorem offDiagonal_nonradial_of_witness (h : L.IsNonRadial) :
    ¬ L.IsRadial :=
  L.not_radial_of_nonradial h

/-- The nonradiality witness is preserved when the deformation factor is viewed
as boundary angular data. -/
theorem angular_witness_of_nonradial (h : L.IsNonRadial) :
    (L.toBoundaryAngularData).HasNonRadialWitness :=
  h

end BoundaryDeformationFactor

/-- Radial factors preserve scalar contact residue: radiality is exactly the
condition demanded by pure scalarity at this abstraction layer. -/
theorem radial_factor_preserves_scalar_contact {P : ReproductionProblem}
    (R : BoundaryContactResidue.{u, v} P) (hR : R.angularData.IsRadial) :
    R.IsScalar :=
  hR

/-- BSO.4: a non-radial contact residue contributes angular data and therefore
spoils pure scalarity. -/
theorem nonradial_factor_spoils_pure_scalarity {P : ReproductionProblem}
    (hscalar : PurelyScalarBoundaryObstruction.{u, v} P)
    (R : BoundaryContactResidue.{u, v} P) (hR : R.HasNonRadialWitness) : False :=
  R.not_scalar_of_witness hR (hscalar R)

/-- Factorization data saying that each boundary deformation factor contributes
to the contact residue through its own angular datum.  This is the formal hook
for the paper's off-diagonal boundary factorization step. -/
structure BoundaryFactorizationData (P : ReproductionProblem) where
  residueOf : BoundaryDeformationFactor.{u, v} P -> BoundaryContactResidue.{u, v} P
  residue_angularData :
    ∀ L : BoundaryDeformationFactor.{u, v} P,
      (residueOf L).angularData = L.toBoundaryAngularData

/-- A concrete boundary factorization formula.

This refines `BoundaryFactorizationData` by recording the analytic formula
inputs separately: the residue angular datum assigned to each deformation
factor, the contact-volume normalization assigned to that factor, and the proof
that the angular datum is exactly the deformation factor's surviving angular
factor. -/
structure BoundaryFactorizationFormula (P : ReproductionProblem) where
  residueAngular :
    BoundaryDeformationFactor.{u, v} P -> BoundaryAngularData.{u, v} P
  contactVolume :
    BoundaryDeformationFactor.{u, v} P -> BoundaryContactVolumeNormalization P
  residue_angular_eq :
    ∀ L : BoundaryDeformationFactor.{u, v} P,
      residueAngular L = L.toBoundaryAngularData

namespace BoundaryFactorizationFormula

variable {P : ReproductionProblem} (F : BoundaryFactorizationFormula P)

/-- The contact residue produced by an explicit boundary factorization formula. -/
def residueOf (L : BoundaryDeformationFactor.{u, v} P) :
    BoundaryContactResidue.{u, v} P where
  angularData := F.residueAngular L
  contactVolume := F.contactVolume L

/-- Forget an explicit formula to the factorization datum used by the BSO.5
logical core. -/
def toBoundaryFactorizationData : BoundaryFactorizationData.{u, v} P where
  residueOf := F.residueOf
  residue_angularData := by
    intro L
    exact F.residue_angular_eq L

@[simp]
theorem residueOf_angularData (L : BoundaryDeformationFactor.{u, v} P) :
    (F.residueOf L).angularData = F.residueAngular L :=
  rfl

/-- In an explicit factorization formula, the produced residue has the angular
datum of the deformation factor. -/
theorem residueOf_angularData_eq_deformation
    (L : BoundaryDeformationFactor.{u, v} P) :
    (F.residueOf L).angularData = L.toBoundaryAngularData :=
  F.residue_angular_eq L

end BoundaryFactorizationFormula

namespace BoundaryFactorizationData

variable {P : ReproductionProblem} (F : BoundaryFactorizationData P)

/-- Non-radiality of a deformation factor survives in the contact residue
provided by boundary factorization. -/
theorem residue_has_nonradial_witness
    (L : BoundaryDeformationFactor.{u, v} P) (hL : L.IsNonRadial) :
    (F.residueOf L).HasNonRadialWitness := by
  have hAngular : (L.toBoundaryAngularData).HasNonRadialWitness :=
    L.angular_witness_of_nonradial hL
  simpa [BoundaryContactResidue.HasNonRadialWitness, F.residue_angularData L] using hAngular

end BoundaryFactorizationData

/-- The boundary deformation factor is constant at the obstruction level:
there is no non-radial boundary angular witness coming from deformation. -/
def BoundaryDeformationFactorConstant (P : ReproductionProblem) : Prop :=
  ∀ L : BoundaryDeformationFactor.{u, v} P, ¬ L.IsNonRadial

namespace PurelyScalarBoundaryObstruction

variable {P : ReproductionProblem}

/-- Pure scalarity says every boundary/contact residue is scalar. -/
theorem residue_scalar
    (h : PurelyScalarBoundaryObstruction.{u, v} P)
    (R : BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  h R

/-- Pure scalarity rules out non-radial angular data in any contact residue. -/
theorem noNonRadialResidue
    (h : PurelyScalarBoundaryObstruction.{u, v} P)
    (R : BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness := by
  intro hR
  exact nonradial_factor_spoils_pure_scalarity h R hR

/-- With boundary factorization, pure scalarity forces every boundary
deformation factor to be constant at the obstruction level. -/
theorem deformationConstant_of_factorization
    (h : PurelyScalarBoundaryObstruction.{u, v} P)
    (F : BoundaryFactorizationData.{u, v} P) :
    BoundaryDeformationFactorConstant.{u, v} P := by
  intro L hL
  exact h.noNonRadialResidue (F.residueOf L)
    (F.residue_has_nonradial_witness L hL)

end PurelyScalarBoundaryObstruction

namespace BoundaryDeformationFactorConstant

variable {P : ReproductionProblem}

/-- Constant boundary deformation factors reject non-radial witnesses. -/
theorem rejectsNonRadial
    (h : BoundaryDeformationFactorConstant.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ¬ L.IsNonRadial :=
  h L

/-- Pointwise contradiction form for a non-radial deformation factor. -/
theorem contradiction
    (h : BoundaryDeformationFactorConstant.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) (hL : L.IsNonRadial) : False :=
  h.rejectsNonRadial L hL

/-- Constant boundary deformation factors reject holomorphic nonconstant
boundary deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (h : BoundaryDeformationFactorConstant.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  h.contradiction H.factor H.isNonRadial

end BoundaryDeformationFactorConstant

/-- Kernel data for the boundary-selected Bergman power-law model. -/
structure BoundaryPowerLawKernelData (P : ReproductionProblem) where
  exponent : Nat
  exponent_ne_zero : exponent ≠ 0
  modelKernel : P.Point -> P.Point -> Complex
  kernel_eq_model : P.Kernel = modelKernel

namespace BoundaryPowerLawKernelData

variable {P : ReproductionProblem} (D : BoundaryPowerLawKernelData P)

/-- The selected exponent is nonzero. -/
theorem exponent_ne_zero' : D.exponent ≠ 0 :=
  D.exponent_ne_zero

/-- The reproduction kernel agrees with the selected boundary power-law model. -/
theorem kernel_eq_powerLaw : P.Kernel = D.modelKernel :=
  D.kernel_eq_model

end BoundaryPowerLawKernelData

/-- Analytic data for the boundary-selected Bergman power-law kernel.

This is intentionally still abstract about the closed-form formula; it records
the exact ingredients needed by downstream papers: a selected exponent, a model
power-law kernel, equality with the reproduction kernel, a standard contact
residue, and the absence of non-radial boundary deformation factors. -/
structure BoundaryBergmanPowerLawModel (P : ReproductionProblem) where
  powerLaw : BoundaryPowerLawKernelData P
  standardContactResidue : BoundaryContactResidue.{u, v} P
  standardContactResidue_standard : standardContactResidue.HasStandardContactVolume
  deformationConstant : BoundaryDeformationFactorConstant.{u, v} P

namespace BoundaryBergmanPowerLawModel

variable {P : ReproductionProblem}

/-- The selected boundary model has a contact residue. -/
theorem has_contact_residue (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    Nonempty (BoundaryContactResidue.{u, v} P) :=
  ⟨BoundaryBergmanPowerLawModel.standardContactResidue M⟩

/-- The boundary-selected power-law exponent is nonzero. -/
theorem exponent_ne_zero (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    M.powerLaw.exponent ≠ 0 :=
  M.powerLaw.exponent_ne_zero'

/-- The reproduction kernel agrees with the boundary-selected power-law model. -/
theorem kernel_eq_powerLaw (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    P.Kernel = M.powerLaw.modelKernel :=
  M.powerLaw.kernel_eq_powerLaw

/-- The selected contact residue has standard contact volume. -/
theorem contactResidue_standard (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    M.standardContactResidue.HasStandardContactVolume :=
  M.standardContactResidue_standard

/-- The selected contact residue exposes its stored standard contact-volume
data directly. -/
def standardContactResidue_standardContactVolumeData
    (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    StandardContactVolumeData P :=
  M.standardContactResidue.storedStandardContactVolumeData

/-- The selected contact residue's stored standard contact-volume data has
nonzero total volume. -/
theorem standardContactResidue_standardContactVolumeData_totalVolume_ne_zero
    (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    (M.standardContactResidue_standardContactVolumeData).totalVolume ≠ 0 :=
  M.standardContactResidue.storedStandardContactVolumeData_totalVolume_ne_zero

/-- The selected contact residue has a nonzero contact-volume coefficient. -/
theorem standardContactResidue_coefficient_ne_zero
    (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    M.standardContactResidue.contactVolume.coefficient ≠ 0 :=
  M.standardContactResidue.contactVolume_coefficient_ne_zero

/-- No non-radial boundary deformation factor survives in the selected model. -/
theorem deformationConstant_holds (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    BoundaryDeformationFactorConstant.{u, v} P :=
  M.deformationConstant

/-- The selected boundary model rejects non-radial boundary deformation
factors directly. -/
theorem rejectsNonRadialBoundaryDeformation
    (M : BoundaryBergmanPowerLawModel.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ¬ L.IsNonRadial :=
  M.deformationConstant_holds.rejectsNonRadial L

/-- The selected boundary model rejects holomorphic nonconstant boundary
deformations directly. -/
theorem rejectsHolomorphicBoundaryDeformation
    (M : BoundaryBergmanPowerLawModel.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  M.deformationConstant_holds.rejectsHolomorphicBoundaryDeformation H

/-- The selected boundary model gives the older class package. -/
theorem toBoundaryBergmanPowerLawClass (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    Nonempty (BoundaryContactResidue.{u, v} P) ∧
      BoundaryDeformationFactorConstant.{u, v} P :=
  ⟨has_contact_residue M, BoundaryBergmanPowerLawModel.deformationConstant M⟩

end BoundaryBergmanPowerLawModel

/-- The boundary-selected Bergman power-law class: the contact residue is
standard and no non-radial deformation factor survives at the boundary. -/
def BoundaryBergmanPowerLawClass (P : ReproductionProblem) : Prop :=
  Nonempty (BoundaryBergmanPowerLawModel.{u, v} P)

namespace BoundaryBergmanPowerLawModel

variable {P : ReproductionProblem}

/-- A concrete boundary-selected power-law model supplies the proposition-level
boundary Bergman power-law class. -/
theorem toBoundaryBergmanPowerLawClassProp
    (M : BoundaryBergmanPowerLawModel.{u, v} P) :
    BoundaryBergmanPowerLawClass.{u, v} P :=
  ⟨M⟩

end BoundaryBergmanPowerLawModel

namespace BoundaryBergmanPowerLawClass

variable {P : ReproductionProblem}

/-- Extract the boundary-selected model from the class package. -/
noncomputable def model
    (h : BoundaryBergmanPowerLawClass.{u, v} P) :
    BoundaryBergmanPowerLawModel.{u, v} P :=
  Classical.choice h

/-- The boundary-selected class has a nonzero power-law exponent. -/
theorem exponent_ne_zero
    (h : BoundaryBergmanPowerLawClass.{u, v} P) :
    (h.model).powerLaw.exponent ≠ 0 :=
  (h.model).exponent_ne_zero

/-- The reproduction kernel agrees with the boundary-selected power-law kernel. -/
theorem kernel_eq_powerLaw
    (h : BoundaryBergmanPowerLawClass.{u, v} P) :
    P.Kernel = (h.model).powerLaw.modelKernel :=
  (h.model).kernel_eq_powerLaw

/-- The extracted boundary-selected model has a standard contact residue. -/
theorem contactResidue_standard
    (h : BoundaryBergmanPowerLawClass.{u, v} P) :
    (h.model).standardContactResidue.HasStandardContactVolume :=
  (h.model).contactResidue_standard

/-- The extracted boundary-selected model has constant deformation factor at the
obstruction level. -/
theorem deformationConstant
    (h : BoundaryBergmanPowerLawClass.{u, v} P) :
    BoundaryDeformationFactorConstant.{u, v} P :=
  (h.model).deformationConstant_holds

/-- The boundary-selected class rejects non-radial boundary deformation
factors directly. -/
theorem rejectsNonRadialBoundaryDeformation
    (h : BoundaryBergmanPowerLawClass.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ¬ L.IsNonRadial :=
  h.deformationConstant.rejectsNonRadial L

/-- The boundary-selected class rejects holomorphic nonconstant boundary
deformations directly. -/
theorem rejectsHolomorphicBoundaryDeformation
    (h : BoundaryBergmanPowerLawClass.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  h.deformationConstant.rejectsHolomorphicBoundaryDeformation H

end BoundaryBergmanPowerLawClass

/-- Hypotheses of the boundary scalar-obstruction rigidity theorem. -/
structure BoundaryRigidityHypotheses (P : ReproductionProblem) where
  scalarBoundary : PurelyScalarBoundaryObstruction.{u, v} P
  contactResidue : BoundaryContactResidue.{u, v} P
  factorization : BoundaryFactorizationData.{u, v} P
  powerLaw : BoundaryPowerLawKernelData P
  contactResidue_standard : contactResidue.HasStandardContactVolume

/-- BSO.5: boundary scalar-obstruction rigidity.

If all surviving boundary/contact angular data is radial, then no off-diagonal
deformation factor can carry a non-radial angular witness. -/
theorem boundary_scalar_obstruction_rigidity {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    BoundaryDeformationFactorConstant.{u, v} P := by
  intro L hnonradial
  exact nonradial_factor_spoils_pure_scalarity h.scalarBoundary
    (h.factorization.residueOf L)
    (h.factorization.residue_has_nonradial_witness L hnonradial)

/-- BSO.6, data-carrying form: scalar Bergman/contact boundary obstruction
selects a concrete Bergman power-law boundary model. -/
def boundary_selection_of_bergman_model {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    BoundaryBergmanPowerLawModel.{u, v} P where
  powerLaw := h.powerLaw
  standardContactResidue := h.contactResidue
  standardContactResidue_standard := h.contactResidue_standard
  deformationConstant := boundary_scalar_obstruction_rigidity h

/-- The BSO.6 selected model keeps the power-law kernel data supplied to the
rigidity hypotheses. -/
theorem boundary_selection_of_bergman_model_powerLaw {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    (boundary_selection_of_bergman_model h).powerLaw = h.powerLaw :=
  rfl

/-- The BSO.6 selected model keeps the boundary/contact residue supplied to the
rigidity hypotheses. -/
theorem boundary_selection_of_bergman_model_contactResidue
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    (boundary_selection_of_bergman_model h).standardContactResidue =
      h.contactResidue :=
  rfl

/-- The BSO.6 selected model keeps the standard contact-volume witness supplied
to the rigidity hypotheses. -/
theorem boundary_selection_of_bergman_model_contactResidue_standard
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    (boundary_selection_of_bergman_model h).standardContactResidue.HasStandardContactVolume :=
  h.contactResidue_standard

/-- The BSO.6 selected model has the selected power-law kernel equality. -/
theorem boundary_selection_of_bergman_model_kernel_eq_powerLaw
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    P.Kernel = (boundary_selection_of_bergman_model h).powerLaw.modelKernel :=
  (boundary_selection_of_bergman_model h).kernel_eq_powerLaw

/-- The BSO.6 selected model rejects non-radial boundary deformation factors. -/
theorem boundary_selection_of_bergman_model_rejectsNonRadialBoundaryDeformation
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ¬ L.IsNonRadial :=
  (boundary_selection_of_bergman_model h).rejectsNonRadialBoundaryDeformation L

/-- The BSO.6 selected model rejects holomorphic nonconstant boundary
deformations. -/
theorem boundary_selection_of_bergman_model_rejectsHolomorphicBoundaryDeformation
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  (boundary_selection_of_bergman_model h).rejectsHolomorphicBoundaryDeformation H

/-- BSO.6: scalar Bergman/contact boundary obstruction selects the Bergman
power-law boundary class. -/
theorem boundary_selection_of_bergman_class {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    BoundaryBergmanPowerLawClass.{u, v} P :=
  (boundary_selection_of_bergman_model h).toBoundaryBergmanPowerLawClassProp

/-- Data package retaining the BSO.5-BSO.6 route from boundary-rigidity
hypotheses to a constant deformation-factor theorem and the selected Bergman
power-law boundary model. -/
structure BoundaryRigidityProofData (P : ReproductionProblem) where
  inputs : BoundaryRigidityHypotheses.{u, v} P
  deformationConstant : BoundaryDeformationFactorConstant.{u, v} P
  deformationConstant_eq :
    deformationConstant = boundary_scalar_obstruction_rigidity inputs
  boundaryModel : BoundaryBergmanPowerLawModel.{u, v} P
  boundaryModel_eq :
    boundaryModel = boundary_selection_of_bergman_model inputs

/-- Build the data-carrying BSO boundary-rigidity proof package. -/
def boundary_rigidity_proof_data {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    BoundaryRigidityProofData.{u, v} P where
  inputs := h
  deformationConstant := boundary_scalar_obstruction_rigidity h
  deformationConstant_eq := rfl
  boundaryModel := boundary_selection_of_bergman_model h
  boundaryModel_eq := rfl

@[simp]
theorem boundary_rigidity_proof_data_inputs {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    (boundary_rigidity_proof_data h).inputs = h :=
  rfl

namespace BoundaryRigidityProofData

variable {P : ReproductionProblem} (D : BoundaryRigidityProofData.{u, v} P)

/-- The package retains the scalar boundary obstruction input. -/
theorem scalarBoundary (D : BoundaryRigidityProofData.{u, v} P) :
    PurelyScalarBoundaryObstruction.{u, v} P :=
  D.inputs.scalarBoundary

/-- The package retains the contact residue input. -/
def contactResidue (D : BoundaryRigidityProofData.{u, v} P) :
    BoundaryContactResidue.{u, v} P :=
  D.inputs.contactResidue

/-- The retained contact residue has the standard contact-volume witness
supplied to the BSO inputs. -/
theorem contactResidue_standard :
    D.contactResidue.HasStandardContactVolume :=
  D.inputs.contactResidue_standard

/-- The retained contact residue exposes its stored standard contact-volume
data directly. -/
def contactResidue_standardContactVolumeData :
    StandardContactVolumeData P :=
  D.contactResidue.storedStandardContactVolumeData

/-- The retained contact residue's standard contact-volume data has nonzero
total volume. -/
theorem contactResidue_standardContactVolumeData_totalVolume_ne_zero :
    D.contactResidue_standardContactVolumeData.totalVolume ≠ 0 :=
  D.contactResidue.storedStandardContactVolumeData_totalVolume_ne_zero

/-- The retained contact residue has a nonzero leading contact-volume
coefficient. -/
theorem contactResidue_coefficient_ne_zero :
    D.contactResidue.contactVolume.coefficient ≠ 0 :=
  D.contactResidue.contactVolume_coefficient_ne_zero

/-- The package retains the boundary factorization input. -/
def factorization (D : BoundaryRigidityProofData.{u, v} P) :
    BoundaryFactorizationData.{u, v} P :=
  D.inputs.factorization

/-- The selected boundary model has a nonzero power-law exponent. -/
theorem boundaryModel_exponent_ne_zero :
    D.boundaryModel.powerLaw.exponent ≠ 0 :=
  D.boundaryModel.exponent_ne_zero

/-- The selected boundary model keeps the power-law kernel data supplied to
the BSO inputs. -/
theorem boundaryModel_powerLaw :
    D.boundaryModel.powerLaw = D.inputs.powerLaw := by
  rw [D.boundaryModel_eq]
  rfl

/-- The selected boundary model keeps the contact residue supplied to the BSO
inputs. -/
theorem boundaryModel_contactResidue :
    D.boundaryModel.standardContactResidue = D.inputs.contactResidue := by
  rw [D.boundaryModel_eq]
  rfl

/-- The selected boundary model keeps the standard contact-volume witness from
the BSO inputs. -/
theorem boundaryModel_contactResidue_standard :
    D.boundaryModel.standardContactResidue.HasStandardContactVolume := by
  rw [D.boundaryModel_contactResidue]
  exact D.inputs.contactResidue_standard

/-- The selected boundary model exposes the same stored standard contact-volume
data as the retained contact-residue input. -/
theorem boundaryModel_standardContactResidue_standardContactVolumeData :
    D.boundaryModel.standardContactResidue.storedStandardContactVolumeData =
      D.contactResidue_standardContactVolumeData := by
  rw [D.boundaryModel_contactResidue]
  rfl

/-- The selected boundary model's standard contact-volume data has nonzero
total volume. -/
theorem boundaryModel_standardContactResidue_standardContactVolumeData_totalVolume_ne_zero :
    D.boundaryModel.standardContactResidue.storedStandardContactVolumeData.totalVolume ≠ 0 := by
  rw [D.boundaryModel_standardContactResidue_standardContactVolumeData]
  exact D.contactResidue_standardContactVolumeData_totalVolume_ne_zero

/-- The selected boundary model's contact residue has a nonzero leading
contact-volume coefficient. -/
theorem boundaryModel_standardContactResidue_coefficient_ne_zero :
    D.boundaryModel.standardContactResidue.contactVolume.coefficient ≠ 0 := by
  rw [D.boundaryModel_contactResidue]
  exact D.contactResidue_coefficient_ne_zero

/-- The selected boundary model keeps the deformation-constant theorem produced
by BSO.5. -/
theorem boundaryModel_deformationConstant :
    D.boundaryModel.deformationConstant = D.deformationConstant := by
  rw [D.boundaryModel_eq, D.deformationConstant_eq]

/-- The selected boundary model has the expected power-law kernel equality. -/
theorem boundaryModel_kernel_eq_powerLaw :
    P.Kernel = D.boundaryModel.powerLaw.modelKernel :=
  D.boundaryModel.kernel_eq_powerLaw

/-- The selected boundary model rejects non-radial boundary deformation
factors directly. -/
theorem boundaryModel_rejectsNonRadialBoundaryDeformation
    (D : BoundaryRigidityProofData.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ¬ L.IsNonRadial :=
  D.boundaryModel.rejectsNonRadialBoundaryDeformation L

/-- The selected boundary model rejects holomorphic nonconstant boundary
deformations directly. -/
theorem boundaryModel_rejectsHolomorphicBoundaryDeformation
    (D : BoundaryRigidityProofData.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  D.boundaryModel.rejectsHolomorphicBoundaryDeformation H

/-- The package rejects non-radial boundary deformation factors via the
retained deformation-constant theorem. -/
theorem rejectsNonRadialBoundaryDeformation
    (D : BoundaryRigidityProofData.{u, v} P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ¬ L.IsNonRadial :=
  D.deformationConstant.rejectsNonRadial L

/-- The package rejects holomorphic nonconstant boundary deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (D : BoundaryRigidityProofData.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  D.deformationConstant.rejectsHolomorphicBoundaryDeformation H

/-- Project the package to the proposition-level boundary Bergman power-law
class. -/
theorem toBoundaryBergmanPowerLawClass
    (D : BoundaryRigidityProofData.{u, v} P) :
    BoundaryBergmanPowerLawClass.{u, v} P :=
  D.boundaryModel.toBoundaryBergmanPowerLawClassProp

end BoundaryRigidityProofData

/-- The constructed BSO proof package retains the deformation-constant theorem
produced by BSO.5. -/
@[simp]
theorem boundary_rigidity_proof_data_deformationConstant
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    (boundary_rigidity_proof_data h).deformationConstant =
      boundary_scalar_obstruction_rigidity h :=
  rfl

/-- The constructed BSO proof package retains the selected boundary Bergman
power-law model. -/
@[simp]
theorem boundary_rigidity_proof_data_boundaryModel
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    (boundary_rigidity_proof_data h).boundaryModel =
      boundary_selection_of_bergman_model h :=
  rfl

/-- The constructed BSO proof package exposes the selected boundary-model
kernel equality. -/
theorem boundary_rigidity_proof_data_boundaryModel_kernel_eq_powerLaw
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    P.Kernel =
      (boundary_rigidity_proof_data h).boundaryModel.powerLaw.modelKernel :=
  (boundary_rigidity_proof_data h).boundaryModel_kernel_eq_powerLaw

/-- The constructed BSO proof package rejects holomorphic nonconstant boundary
deformations directly. -/
theorem boundary_rigidity_proof_data_rejectsHolomorphicBoundaryDeformation
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P)
    (H : HolomorphicBoundaryDeformation.{u, v} P) : False :=
  (boundary_rigidity_proof_data h).rejectsHolomorphicBoundaryDeformation H

/-- The constructed BSO proof package projects directly to the boundary
Bergman power-law class. -/
theorem boundary_rigidity_proof_data_toBoundaryBergmanPowerLawClass
    {P : ReproductionProblem}
    (h : BoundaryRigidityHypotheses.{u, v} P) :
    BoundaryBergmanPowerLawClass.{u, v} P :=
  (boundary_rigidity_proof_data h).toBoundaryBergmanPowerLawClass

/-- The new boundary-selected power-law package still exposes the older
contact-residue-plus-constant-deformation interface. -/
theorem boundary_selection_old_interface {P : ReproductionProblem}
    (h : BoundaryBergmanPowerLawClass.{u, v} P) :
    Nonempty (BoundaryContactResidue.{u, v} P) ∧
      BoundaryDeformationFactorConstant.{u, v} P := by
  rcases h with ⟨M⟩
  exact BoundaryBergmanPowerLawModel.toBoundaryBergmanPowerLawClass M

end BoundaryScalarObstruction
end Drk
