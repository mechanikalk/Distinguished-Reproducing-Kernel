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

variable {P : ReproductionProblem} {l : Filter ι}

/-- FPL 5.1: the boundary/contact integral has the same coefficient as the
scalar boundary-layer residue. -/
theorem boundary_contact_integral_identity
    (D : BoundaryScalarObstruction.BoundaryLayerContactResidueData P l) :
    D.contactVolume.coefficient = D.asymptotic.boundaryCoefficient :=
  D.contactVolume_coefficient

/-- FPL 5.2: the scalar residue is realized as standard boundary contact
volume. -/
theorem residue_as_boundary_contact_volume
    (D : BoundaryScalarObstruction.BoundaryLayerContactResidueData P l) :
    D.contactResidue.HasStandardContactVolume :=
  D.contactResidue_isStandard

end NoFreeParameters
end Drk
