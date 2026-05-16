import Drk.Papers.NoFreeParameters.ScalarObstruction
import Drk.Papers.BoundaryScalarObstruction

/-!
# No Free Parameters: Contact Residue Layer

This file gives FPL Section 5 theorem names to the conversion from the scalar
boundary-layer residue to boundary/contact-volume residue data.  The conversion
is supplied by the boundary scalar-obstruction companion paper.
-/

namespace Drk
namespace NoFreeParameters

open Filter

universe v

variable {ι : Type v}

/-- FPL Section 5 data interpreting the scalar residue as contact-volume data.

The scalar asymptotic comes from FPL Section 4/SOR.  The
`standardContactVolume` field records structured geometric data identifying the
selected boundary measure with the standard contact-volume normalization.
-/
structure ContactResidueData (P : ReproductionProblem) (l : Filter ι) where
  scalar : ScalarObstructionIntegralData P l
  standardContactVolume : BoundaryScalarObstruction.StandardContactVolumeData P

namespace ContactResidueData

variable {P : ReproductionProblem} {l : Filter ι}
    (D : ContactResidueData P l)

/-- The companion-owned BSO/SOR bridge package underlying FPL Section 5. -/
noncomputable def boundaryLayerContactResidueData :
    BoundaryScalarObstruction.BoundaryLayerContactResidueData P l where
  asymptotic := D.scalar.asymptotic
  standardContactVolume := D.standardContactVolume

/-- The retained companion bridge keeps the scalar asymptotic from FPL
Section 4. -/
theorem boundaryLayerContactResidueData_asymptotic :
    D.boundaryLayerContactResidueData.asymptotic = D.scalar.asymptotic :=
  rfl

/-- The retained companion bridge keeps the selected standard contact-volume
data. -/
theorem boundaryLayerContactResidueData_standardContactVolume :
    D.boundaryLayerContactResidueData.standardContactVolume =
      D.standardContactVolume :=
  rfl

/-- The contact-volume normalization determined by the scalar boundary-layer
coefficient. -/
noncomputable def contactVolume :
    BoundaryScalarObstruction.BoundaryContactVolumeNormalization P :=
  D.boundaryLayerContactResidueData.contactVolume

/-- The scalar boundary/contact residue determined by the same coefficient. -/
noncomputable def contactResidue :
    BoundaryScalarObstruction.BoundaryContactResidue.{0, 0} P :=
  D.boundaryLayerContactResidueData.contactResidue

/-- The FPL contact-volume normalization is exactly the companion bridge's
contact-volume normalization. -/
theorem contactVolume_eq_boundaryLayerContactResidueData :
    D.contactVolume = D.boundaryLayerContactResidueData.contactVolume :=
  rfl

/-- The FPL contact residue is exactly the companion bridge's scalar contact
residue. -/
theorem contactResidue_eq_boundaryLayerContactResidueData :
    D.contactResidue = D.boundaryLayerContactResidueData.contactResidue :=
  rfl

/-- FPL 5.1: the boundary/contact integral has the same coefficient as the
scalar boundary-layer residue. -/
theorem boundary_contact_integral_identity :
    D.contactVolume.coefficient = D.scalar.boundaryResidue :=
  rfl

/-- The selected standard contact volume has nonzero total volume. -/
theorem standardContactVolume_totalVolume_ne_zero :
    D.standardContactVolume.totalVolume ≠ 0 :=
  D.standardContactVolume.totalVolume_ne_zero

/-- The contact-volume normalization contains the selected standard contact
volume data. -/
theorem contactVolume_standardContactVolume :
    D.contactVolume.standardContactVolume = D.standardContactVolume :=
  D.boundaryLayerContactResidueData.contactVolume_standardContactVolume

/-- The contact-volume normalization produced from the scalar residue is
standard. -/
theorem contactVolume_isStandard :
    D.contactVolume.IsStandard :=
  D.boundaryLayerContactResidueData.contactVolume_isStandard

/-- The residue package uses exactly the contact-volume normalization produced
from the scalar asymptotic. -/
theorem contactResidue_contactVolume :
    D.contactResidue.contactVolume = D.contactVolume :=
  rfl

/-- The contact residue carries the scalar boundary-layer residue as its
contact-volume coefficient. -/
theorem contactResidue_coefficient_eq_boundaryResidue :
    D.contactResidue.contactVolume.coefficient = D.scalar.boundaryResidue := by
  rw [D.contactResidue_contactVolume]
  exact D.boundary_contact_integral_identity

/-- FPL 5.2: the scalar residue is realized as standard boundary contact
volume. -/
theorem residue_as_boundary_contact_volume :
    D.contactResidue.HasStandardContactVolume :=
  D.boundaryLayerContactResidueData.contactResidue_isStandard

/-- The contact residue produced by the scalar boundary-layer data is scalar:
no angular dependence survives this residue channel. -/
theorem contactResidue_isScalar :
    D.contactResidue.IsScalar :=
  D.boundaryLayerContactResidueData.contactResidue_isScalar

/-- The produced scalar contact residue carries no non-radial angular witness. -/
theorem contactResidue_noNonRadialWitness :
    ¬ D.contactResidue.HasNonRadialWitness := by
  intro h
  exact D.contactResidue.not_scalar_of_witness h D.contactResidue_isScalar

/-- The standard contact-volume data can be recovered directly from the
produced contact residue. -/
theorem contactResidue_standardContactVolume :
    D.contactResidue.contactVolume.standardContactVolume = D.standardContactVolume := by
  rw [D.contactResidue_contactVolume]
  exact D.contactVolume_standardContactVolume

/-- The contact-volume coefficient is nonzero because the scalar residue is
nonzero. -/
theorem contactVolume_coefficient_ne_zero :
    D.contactVolume.coefficient ≠ 0 :=
  D.boundaryLayerContactResidueData.contactVolume_coefficient_ne_zero

/-- The produced contact residue has nonzero leading coefficient. -/
theorem contactResidue_coefficient_ne_zero :
    D.contactResidue.contactVolume.coefficient ≠ 0 := by
  rw [D.contactResidue_coefficient_eq_boundaryResidue]
  exact D.scalar.scalar_residue_ne_zero

end ContactResidueData

end NoFreeParameters
end Drk
