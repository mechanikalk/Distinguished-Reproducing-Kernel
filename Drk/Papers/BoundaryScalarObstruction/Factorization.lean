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
end Drk
