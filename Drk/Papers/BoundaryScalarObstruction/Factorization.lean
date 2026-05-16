import Drk.Papers.BoundaryScalarObstruction.Basic
import Drk.Papers.ScalarObstructionRigidity.SphericalAverage

/-!
# Boundary Scalar-Obstruction Rigidity: Factorization Constructors

This file supplies reusable constructors for the factorization hypothesis in
`BoundaryScalarObstruction.Basic`.

The first constructor records the formal content of the off-diagonal
factorization step: a deformation factor contributes to the boundary contact
residue through exactly its own angular datum.  The second constructor connects
the scalar boundary-layer asymptotic data from SOR to an actual scalar contact
residue with no angular variation.
-/

namespace Drk
namespace BoundaryScalarObstruction

universe u v

/-- The canonical contact residue attached to a deformation factor when the
boundary factorization step identifies the surviving angular datum with the
factor itself. -/
def BoundaryDeformationFactor.toContactResidue {P : ReproductionProblem}
    (L : BoundaryDeformationFactor.{u, v} P)
    (contactVolume : BoundaryContactVolumeNormalization P) :
    BoundaryContactResidue.{u, v} P where
  angularData := L.toBoundaryAngularData
  contactVolume := contactVolume

/-- The canonical factorization datum obtained once each deformation factor has
been assigned its contact-volume normalization. -/
def BoundaryFactorizationData.ofContactVolumeNormalization {P : ReproductionProblem}
    (contactVolume : BoundaryDeformationFactor.{u, v} P ->
      BoundaryContactVolumeNormalization P) :
    BoundaryFactorizationData.{u, v} P where
  residueOf := fun L => L.toContactResidue (contactVolume L)
  residue_angularData := fun _L => rfl

/-- The canonical explicit boundary factorization formula: the residue angular
datum is exactly the deformation factor's angular datum, and the contact-volume
normalization is supplied separately. -/
def BoundaryFactorizationFormula.ofContactVolumeNormalization {P : ReproductionProblem}
    (contactVolume : BoundaryDeformationFactor.{u, v} P ->
      BoundaryContactVolumeNormalization P) :
    BoundaryFactorizationFormula.{u, v} P where
  residueAngular := fun L => L.toBoundaryAngularData
  contactVolume := contactVolume
  residue_angular_eq := fun _L => rfl

/-- The explicit canonical formula forgets to the canonical factorization datum. -/
theorem BoundaryFactorizationFormula.ofContactVolumeNormalization_toData
    {P : ReproductionProblem}
    (contactVolume : BoundaryDeformationFactor.{u, v} P ->
      BoundaryContactVolumeNormalization P) :
    BoundaryFactorizationFormula.toBoundaryFactorizationData
      (BoundaryFactorizationFormula.ofContactVolumeNormalization contactVolume) =
      BoundaryFactorizationData.ofContactVolumeNormalization contactVolume :=
  rfl

/-- Under the canonical factorization datum, the residue of a factor has exactly
the factor's angular datum. -/
theorem BoundaryFactorizationData.ofContactVolumeNormalization_residue_angularData
    {P : ReproductionProblem}
    (contactVolume : BoundaryDeformationFactor.{u, v} P ->
      BoundaryContactVolumeNormalization P)
    (L : BoundaryDeformationFactor.{u, v} P) :
    ((BoundaryFactorizationData.ofContactVolumeNormalization contactVolume).residueOf L).angularData =
      L.toBoundaryAngularData :=
  rfl

/-- The canonical factorization datum preserves non-radial witnesses. -/
theorem BoundaryFactorizationData.ofContactVolumeNormalization_residue_has_nonradial_witness
    {P : ReproductionProblem}
    (contactVolume : BoundaryDeformationFactor.{u, v} P ->
      BoundaryContactVolumeNormalization P)
    (L : BoundaryDeformationFactor.{u, v} P) (hL : L.IsNonRadial) :
    BoundaryContactResidue.HasNonRadialWitness
      ((BoundaryFactorizationData.ofContactVolumeNormalization contactVolume).residueOf L) :=
  BoundaryFactorizationData.residue_has_nonradial_witness
    (BoundaryFactorizationData.ofContactVolumeNormalization contactVolume) L hL

/-- Constant angular data on a one-point boundary/contact model.  This is the
scalar contact-volume residue shape produced by a purely radial boundary-layer
asymptotic. -/
def scalarBoundaryAngularData (P : ReproductionProblem) (c : Complex) :
    BoundaryAngularData.{0, 0} P where
  point := PUnit
  radiusType := PUnit
  radius := fun _ => PUnit.unit
  factor := fun _ => c

/-- Constant one-point angular data is radial. -/
theorem scalarBoundaryAngularData_isRadial (P : ReproductionProblem) (c : Complex) :
    (scalarBoundaryAngularData P c).IsRadial := by
  intro x y _hxy
  cases x
  cases y
  rfl

/-- The scalar contact residue determined by a boundary coefficient. -/
def scalarBoundaryContactResidue (P : ReproductionProblem) (c : Complex)
    (contactVolume : BoundaryContactVolumeNormalization P) :
    BoundaryContactResidue.{0, 0} P where
  angularData := scalarBoundaryAngularData P c
  contactVolume := contactVolume

/-- Scalar boundary contact residues are scalar in the BSO sense. -/
theorem scalarBoundaryContactResidue_isScalar (P : ReproductionProblem) (c : Complex)
    (contactVolume : BoundaryContactVolumeNormalization P) :
    (scalarBoundaryContactResidue P c contactVolume).IsScalar :=
  scalarBoundaryAngularData_isRadial P c

end BoundaryScalarObstruction

namespace ScalarObstructionRigidity

open Filter

variable {ι : Type v} {l : Filter ι}

/-- A scalar boundary-layer asymptotic from SOR supplies the contact-volume
normalization coefficient for BSO. -/
noncomputable def BoundaryLayerScalarAsymptoticData.toBoundaryContactVolumeNormalization
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    BoundaryScalarObstruction.BoundaryContactVolumeNormalization P where
  coefficient := A.boundaryCoefficient
  coefficient_ne_zero := A.boundaryCoefficient_ne_zero
  standardContactVolume := standardContactVolume

/-- The SOR-built contact-volume normalization is standard because it contains
standard contact-volume data. -/
theorem BoundaryLayerScalarAsymptoticData.toBoundaryContactVolumeNormalization_isStandard
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    (A.toBoundaryContactVolumeNormalization P standardContactVolume).IsStandard :=
  BoundaryScalarObstruction.BoundaryContactVolumeNormalization.isStandard
    (A.toBoundaryContactVolumeNormalization P standardContactVolume)

/-- The SOR-built contact-volume normalization keeps the scalar asymptotic's
nonzero boundary coefficient proof. -/
theorem BoundaryLayerScalarAsymptoticData.toBoundaryContactVolumeNormalization_coefficient_ne_zero
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    (A.toBoundaryContactVolumeNormalization P standardContactVolume).coefficient ≠ 0 :=
  A.boundaryCoefficient_ne_zero

/-- A scalar boundary-layer asymptotic from SOR gives a scalar contact residue:
only the boundary coefficient survives as constant angular data. -/
noncomputable def BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    BoundaryScalarObstruction.BoundaryContactResidue.{0, 0} P :=
  BoundaryScalarObstruction.scalarBoundaryContactResidue
    P A.boundaryCoefficient
    (A.toBoundaryContactVolumeNormalization P standardContactVolume)

/-- The contact residue produced by scalar boundary-layer asymptotic data is
scalar. -/
theorem BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_isScalar
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    (A.toScalarBoundaryContactResidue P standardContactVolume).IsScalar :=
  BoundaryScalarObstruction.scalarBoundaryContactResidue_isScalar
    P A.boundaryCoefficient
    (A.toBoundaryContactVolumeNormalization P standardContactVolume)

/-- The SOR-built scalar contact residue records the same leading boundary
coefficient as the scalar asymptotic data. -/
theorem BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_coefficient
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    (A.toScalarBoundaryContactResidue P standardContactVolume).contactVolume.coefficient =
      A.boundaryCoefficient :=
  rfl

/-- The scalar contact residue produced by SOR has standard contact-volume data. -/
theorem BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_isStandard
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    (A.toScalarBoundaryContactResidue P standardContactVolume).HasStandardContactVolume :=
  BoundaryScalarObstruction.BoundaryContactVolumeNormalization.isStandard
    (A.toBoundaryContactVolumeNormalization P standardContactVolume)

/-- The scalar contact residue produced by SOR has a nonzero contact-volume
coefficient. -/
theorem BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_coefficient_ne_zero
    (A : BoundaryLayerScalarAsymptoticData l) (P : ReproductionProblem)
    (standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P) :
    (A.toScalarBoundaryContactResidue P standardContactVolume).contactVolume.coefficient ≠ 0 :=
  A.boundaryCoefficient_ne_zero

end ScalarObstructionRigidity

namespace BoundaryScalarObstruction

variable {ι : Type v} {l : Filter ι}

/-- Companion-owned bridge from SOR scalar boundary-layer asymptotics to the
BSO scalar contact-residue package.

The asymptotic supplies the nonzero scalar boundary coefficient; the selected
standard contact-volume data supplies the geometric normalization.  Keeping
both inputs in one object gives FPL Section 5 a single companion-paper output
to import instead of rebuilding the conversion locally. -/
structure BoundaryLayerContactResidueData
    (P : ReproductionProblem) (l : Filter ι) where
  asymptotic : ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData l
  standardContactVolume : StandardContactVolumeData P

namespace BoundaryLayerContactResidueData

variable {P : ReproductionProblem} (D : BoundaryLayerContactResidueData P l)

/-- The contact-volume normalization determined by the scalar boundary-layer
coefficient. -/
noncomputable def contactVolume :
    BoundaryContactVolumeNormalization P :=
  D.asymptotic.toBoundaryContactVolumeNormalization
    P D.standardContactVolume

/-- The scalar contact residue determined by the same boundary-layer
coefficient and standard contact-volume normalization. -/
noncomputable def contactResidue :
    BoundaryContactResidue.{0, 0} P :=
  D.asymptotic.toScalarBoundaryContactResidue
    P D.standardContactVolume

/-- The companion bridge keeps the SOR boundary coefficient as the
contact-volume coefficient. -/
theorem contactVolume_coefficient :
    D.contactVolume.coefficient = D.asymptotic.boundaryCoefficient :=
  rfl

/-- The contact-volume normalization contains the supplied standard
contact-volume data. -/
theorem contactVolume_standardContactVolume :
    D.contactVolume.standardContactVolume = D.standardContactVolume :=
  rfl

/-- The contact-volume normalization is standard. -/
theorem contactVolume_isStandard :
    D.contactVolume.IsStandard :=
  D.asymptotic.toBoundaryContactVolumeNormalization_isStandard
    P D.standardContactVolume

/-- The contact-volume coefficient is nonzero because the scalar
boundary-layer coefficient is nonzero. -/
theorem contactVolume_coefficient_ne_zero :
    D.contactVolume.coefficient ≠ 0 :=
  D.asymptotic.toBoundaryContactVolumeNormalization_coefficient_ne_zero
    P D.standardContactVolume

/-- The produced scalar contact residue uses the same contact-volume
normalization. -/
theorem contactResidue_contactVolume :
    D.contactResidue.contactVolume = D.contactVolume :=
  rfl

/-- The produced contact residue is scalar: no angular dependence survives this
boundary-layer channel. -/
theorem contactResidue_isScalar :
    D.contactResidue.IsScalar :=
  D.asymptotic.toScalarBoundaryContactResidue_isScalar
    P D.standardContactVolume

/-- The produced scalar contact residue has standard contact-volume data. -/
theorem contactResidue_isStandard :
    D.contactResidue.HasStandardContactVolume :=
  D.asymptotic.toScalarBoundaryContactResidue_isStandard
    P D.standardContactVolume

/-- The produced scalar contact residue records the same boundary coefficient
as the scalar asymptotic data. -/
theorem contactResidue_coefficient :
    D.contactResidue.contactVolume.coefficient =
      D.asymptotic.boundaryCoefficient :=
  D.asymptotic.toScalarBoundaryContactResidue_coefficient
    P D.standardContactVolume

/-- The produced scalar contact residue has nonzero contact-volume
coefficient. -/
theorem contactResidue_coefficient_ne_zero :
    D.contactResidue.contactVolume.coefficient ≠ 0 :=
  D.asymptotic.toScalarBoundaryContactResidue_coefficient_ne_zero
    P D.standardContactVolume

/-- The produced scalar contact residue carries no non-radial angular witness. -/
theorem contactResidue_noNonRadialWitness :
    ¬ D.contactResidue.HasNonRadialWitness := by
  intro h
  exact D.contactResidue.not_scalar_of_witness h D.contactResidue_isScalar

/-- The standard contact-volume data can be read back from the produced contact
residue. -/
theorem contactResidue_standardContactVolume :
    D.contactResidue.contactVolume.standardContactVolume =
      D.standardContactVolume := by
  rw [D.contactResidue_contactVolume]
  exact D.contactVolume_standardContactVolume

end BoundaryLayerContactResidueData

end BoundaryScalarObstruction

end Drk
