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

/-- The contact-volume normalization determined by the scalar boundary-layer
coefficient. -/
noncomputable def contactVolume :
    BoundaryScalarObstruction.BoundaryContactVolumeNormalization P :=
  D.boundaryLayerContactResidueData.contactVolume

/-- The scalar boundary/contact residue determined by the same coefficient. -/
noncomputable def contactResidue :
    BoundaryScalarObstruction.BoundaryContactResidue.{0, 0} P :=
  D.boundaryLayerContactResidueData.contactResidue

/-- FPL 5.1: the boundary/contact integral has the same coefficient as the
scalar boundary-layer residue. -/
theorem boundary_contact_integral_identity :
    D.contactVolume.coefficient = D.scalar.boundaryResidue :=
  rfl

/-- FPL 5.2: the scalar residue is realized as standard boundary contact
volume. -/
theorem residue_as_boundary_contact_volume :
    D.contactResidue.HasStandardContactVolume :=
  D.boundaryLayerContactResidueData.contactResidue_isStandard

end ContactResidueData

end NoFreeParameters
end Drk
