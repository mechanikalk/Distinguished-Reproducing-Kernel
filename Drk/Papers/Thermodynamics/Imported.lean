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

variable {P : ReproductionProblem}

/-- The upstream FPL global branch has forced complex dimension two. -/
theorem globalCH2_complexDimension_forced
    (G : NoFreeParameters.GlobalCH2IdentificationData.{u, v} P) :
    G.curvature.complexDimension = 2 :=
  G.curvature.complexDimension_forced

/-- The upstream FPL global branch has the selected curvature scale. -/
theorem globalCH2_curvatureScale_forced
    (G : NoFreeParameters.GlobalCH2IdentificationData.{u, v} P) :
    G.curvature.curvatureScale = (2 : ℝ) / 3 :=
  G.curvature.curvatureScale_forced

/-- The upstream FPL global branch has holomorphic sectional curvature `-1`. -/
theorem globalCH2_holomorphicSectionalCurvature_forced
    (G : NoFreeParameters.GlobalCH2IdentificationData.{u, v} P) :
    G.curvature.holomorphicSectionalCurvature = -1 :=
  G.curvature.holomorphicSectionalCurvature_forced

/-- The upstream FPL global branch exposes the log-diagonal potential formula
used by thermodynamic energy interpretations. -/
theorem globalCH2_potential_eq_log_kernel_diagonal
    (G : NoFreeParameters.GlobalCH2IdentificationData.{u, v} P)
    (z : P.Point) :
    G.geometry.potential z = Real.log (Complex.re (P.Kernel z z)) :=
  G.geometry.potential_eq_log_kernel_diagonal z

/-- The upstream FPL normalized-ball coordinate map is bijective. -/
theorem globalCH2_normalizedBallMap_bijective
    (G : NoFreeParameters.GlobalCH2IdentificationData.{u, v} P) :
    Function.Bijective G.globalTopology.normalizedBallMap :=
  G.globalTopology.normalizedBallMap_bijective

/-- The upstream FPL canonical `CH^2` package has forced complex dimension
two. -/
theorem canonicalCH2_complexDimension_forced
    (C : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P) :
    C.globalIdentification.curvature.complexDimension = 2 :=
  C.globalIdentification.curvature.complexDimension_forced

/-- The upstream FPL canonical `CH^2` package has real dimension four. -/
theorem canonicalCH2_realDimension_eq_four
    (C : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P) :
    C.realDimension = 4 :=
  NoFreeParameters.CanonicalCH2NormalizationData.realDimension_eq_four C

/-- The upstream FPL canonical normalized-ball coordinate map is bijective. -/
theorem canonicalCH2_normalizedBallMap_bijective
    (C : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P) :
    Function.Bijective
      C.globalIdentification.globalTopology.normalizedBallMap :=
  C.globalIdentification.globalTopology.normalizedBallMap_bijective

/-- The upstream FPL canonical branch retains the standard contact-volume
witness selected by the boundary power-law model. -/
theorem canonicalCH2_boundaryContactResidue_standard
    (C : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P) :
    (C.globalIdentification.hyperbolicBergman.1.model).standardContactResidue.HasStandardContactVolume :=
  C.globalIdentification.hyperbolicBergman.1.contactResidue_standard

/-- The FPL single-channel package closes the selected channel exactly back to
the problem kernel. -/
theorem singleChannel_selectedChannel_exact
    (D : NoFreeParameters.SingleChannelExteriorAbsorptionData.{u, v} P) :
    P.Closure D.selection.channel.normalizedKernel = P.Kernel :=
  D.selection.selectedChannel_exact

/-- The FPL single-channel package already forces complex dimension two. -/
theorem singleChannel_complexDimension_eq_two
    (D : NoFreeParameters.SingleChannelExteriorAbsorptionData.{u, v} P) :
    D.exteriorAbsorption.form.complexDimension = 2 :=
  D.exteriorAbsorption.complexDimension_eq_two

end FPL

end Thermodynamics
end Drk
