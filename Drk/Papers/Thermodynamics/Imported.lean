import Drk.Papers.NoFreeParameters

/-!
# Thermodynamics: Imported FPL Exact Branch

This module exposes the upstream FPL exact-branch facts consumed by the
thermodynamics extension paper.  It intentionally does not repackage the FPL
branch as a new thermodynamics-local structure.
-/

namespace Drk
namespace Thermodynamics

namespace FPL

universe u v

/-- Direct alias for the FPL global `CH^2` identification data. -/
abbrev GlobalCH2IdentificationData (P : ReproductionProblem) : Type _ :=
  NoFreeParameters.GlobalCH2IdentificationData.{u, v} P

/-- Direct alias for the FPL canonical `CH^2` normalization data. -/
abbrev CanonicalCH2NormalizationData (P : ReproductionProblem) : Type _ :=
  NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P

/-- Direct alias for the FPL single-channel exterior absorption package. -/
abbrev SingleChannelExteriorAbsorptionData (P : ReproductionProblem) : Type _ :=
  NoFreeParameters.SingleChannelExteriorAbsorptionData.{u, v} P

end FPL

end Thermodynamics
end Drk
