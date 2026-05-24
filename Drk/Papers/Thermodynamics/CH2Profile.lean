import Drk.Papers.NoFreeParameters.IntrinsicRadial

/-!
# Thermodynamics: FPL Exact CH2 Profile References

Direct references to the exact `CH^2` profile results already proved in the
FPL paper.  The companion closed-form data is the source object; the FPL layer
computes contrast and diagonal intrinsic-radius forms from it directly.
-/

namespace Drk
namespace Thermodynamics

namespace FPL

universe u v

/-- Direct alias for the companion closed-form Euclidean Bergman power-law data
used by the FPL intrinsic-radial profile constructors. -/
abbrev ClosedFormEuclideanProfileData
    (P : ReproductionProblem) : Type _ :=
  BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P

end FPL

end Thermodynamics
end Drk
