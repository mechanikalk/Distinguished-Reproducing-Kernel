import Drk.Papers.NoFreeParameters.IntrinsicRadial

/-!
# Thermodynamics: FPL Exact CH2 Profile References

Direct references to the exact `CH^2` profile results already proved in the
FPL paper.  This module intentionally avoids re-creating a thermodynamics-local
profile data interface.
-/

namespace Drk
namespace Thermodynamics

namespace FPL

universe u v

/-- Direct alias for the FPL closed-form Euclidean intrinsic-radial package. -/
abbrev ClosedFormEuclideanIntrinsicRadialData
    (P : ReproductionProblem) : Type _ :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P

end FPL

end Thermodynamics
end Drk
