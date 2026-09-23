import Mathlib.Data.Complex.Basic

/-!
# Stage 8 CH2 Bisector And CR Atlas Target

This file names the bisector, spinal sphere, and CR atlas targets.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

inductive CH2BisectorObject where
  | bisector
  | spinalSphere
  | contactAtlas
  | heisenbergChartOverlap
  | chainCRCircle
deriving DecidableEq, Repr

inductive CH2BisectorEquationKind where
  | denominatorCleared
  | boundaryTrace
  | heisenbergBoundaryFormula
  | contactConformal
deriving DecidableEq, Repr

inductive CH2BisectorLaw where
  | projectiveScaling
  | focusSwap
  | kernelEquidistance
  | unitaryCovariance
  | spinalBoundaryTrace
  | heisenbergFiniteFormula
  | heisenbergInfinityCondition
  | omittedPoleChart
  | atlasCoverage
  | coordinateUniqueness
  | overlapScalarLaw
  | chartOverlapContactConformal
  | contactVolumeConformal
  | boundaryKernelAtlasCovariance
  | crossRatioAtlasInvariant
  | cartanPhaseAtlasInvariant
  | affineAtlasTransition
  | inversionAtlasTransition
  | chainFiniteEquation
  | chainCRCircle
deriving DecidableEq, Repr

def equationKind : CH2BisectorObject -> CH2BisectorEquationKind
  | .bisector => .denominatorCleared
  | .spinalSphere => .boundaryTrace
  | .contactAtlas => .contactConformal
  | .heisenbergChartOverlap => .contactConformal
  | .chainCRCircle => .contactConformal

theorem bisector_uses_denominatorCleared_equation :
    equationKind .bisector = .denominatorCleared := rfl

theorem spinalSphere_is_boundaryTrace :
    equationKind .spinalSphere = .boundaryTrace := rfl

theorem chartOverlap_is_contactConformal :
    equationKind .heisenbergChartOverlap = .contactConformal := rfl

theorem contactAtlas_is_contactConformal :
    equationKind .contactAtlas = .contactConformal := rfl

inductive supportsLaw : CH2BisectorObject -> CH2BisectorLaw -> Prop where
  | bisector_projectiveScaling :
      supportsLaw .bisector .projectiveScaling
  | bisector_focusSwap :
      supportsLaw .bisector .focusSwap
  | bisector_kernelEquidistance :
      supportsLaw .bisector .kernelEquidistance
  | bisector_unitaryCovariance :
      supportsLaw .bisector .unitaryCovariance
  | spinal_boundaryTrace :
      supportsLaw .spinalSphere .spinalBoundaryTrace
  | spinal_heisenbergFiniteFormula :
      supportsLaw .spinalSphere .heisenbergFiniteFormula
  | spinal_heisenbergInfinityCondition :
      supportsLaw .spinalSphere .heisenbergInfinityCondition
  | atlas_omittedPoleChart :
      supportsLaw .contactAtlas .omittedPoleChart
  | atlas_coverage :
      supportsLaw .contactAtlas .atlasCoverage
  | atlas_coordinateUniqueness :
      supportsLaw .contactAtlas .coordinateUniqueness
  | atlas_overlapScalarLaw :
      supportsLaw .contactAtlas .overlapScalarLaw
  | atlas_contactVolumeConformal :
      supportsLaw .contactAtlas .contactVolumeConformal
  | atlas_boundaryKernelAtlasCovariance :
      supportsLaw .contactAtlas .boundaryKernelAtlasCovariance
  | atlas_crossRatioAtlasInvariant :
      supportsLaw .contactAtlas .crossRatioAtlasInvariant
  | atlas_cartanPhaseAtlasInvariant :
      supportsLaw .contactAtlas .cartanPhaseAtlasInvariant
  | atlas_affineAtlasTransition :
      supportsLaw .contactAtlas .affineAtlasTransition
  | atlas_inversionAtlasTransition :
      supportsLaw .contactAtlas .inversionAtlasTransition
  | chartOverlap_contactConformal :
      supportsLaw .heisenbergChartOverlap .chartOverlapContactConformal
  | chainCRCircle_finiteEquation :
      supportsLaw .chainCRCircle .chainFiniteEquation
  | chainCRCircle_target :
      supportsLaw .chainCRCircle .chainCRCircle

theorem bisector_has_projectiveScaling :
    supportsLaw .bisector .projectiveScaling :=
  supportsLaw.bisector_projectiveScaling

theorem bisector_has_focusSwap :
    supportsLaw .bisector .focusSwap :=
  supportsLaw.bisector_focusSwap

theorem bisector_has_kernelEquidistance :
    supportsLaw .bisector .kernelEquidistance :=
  supportsLaw.bisector_kernelEquidistance

theorem bisector_has_unitaryCovariance :
    supportsLaw .bisector .unitaryCovariance :=
  supportsLaw.bisector_unitaryCovariance

theorem spinalSphere_has_boundaryTrace :
    supportsLaw .spinalSphere .spinalBoundaryTrace :=
  supportsLaw.spinal_boundaryTrace

theorem spinalSphere_has_heisenbergFiniteFormula :
    supportsLaw .spinalSphere .heisenbergFiniteFormula :=
  supportsLaw.spinal_heisenbergFiniteFormula

theorem spinalSphere_has_heisenbergInfinityCondition :
    supportsLaw .spinalSphere .heisenbergInfinityCondition :=
  supportsLaw.spinal_heisenbergInfinityCondition

theorem contactAtlas_has_omittedPoleChart :
    supportsLaw .contactAtlas .omittedPoleChart :=
  supportsLaw.atlas_omittedPoleChart

theorem contactAtlas_has_atlasCoverage :
    supportsLaw .contactAtlas .atlasCoverage :=
  supportsLaw.atlas_coverage

theorem contactAtlas_has_coordinateUniqueness :
    supportsLaw .contactAtlas .coordinateUniqueness :=
  supportsLaw.atlas_coordinateUniqueness

theorem contactAtlas_has_overlapScalarLaw :
    supportsLaw .contactAtlas .overlapScalarLaw :=
  supportsLaw.atlas_overlapScalarLaw

theorem contactAtlas_has_contactVolumeConformal :
    supportsLaw .contactAtlas .contactVolumeConformal :=
  supportsLaw.atlas_contactVolumeConformal

theorem contactAtlas_has_boundaryKernelAtlasCovariance :
    supportsLaw .contactAtlas .boundaryKernelAtlasCovariance :=
  supportsLaw.atlas_boundaryKernelAtlasCovariance

theorem contactAtlas_has_crossRatioAtlasInvariant :
    supportsLaw .contactAtlas .crossRatioAtlasInvariant :=
  supportsLaw.atlas_crossRatioAtlasInvariant

theorem contactAtlas_has_cartanPhaseAtlasInvariant :
    supportsLaw .contactAtlas .cartanPhaseAtlasInvariant :=
  supportsLaw.atlas_cartanPhaseAtlasInvariant

theorem contactAtlas_has_affineAtlasTransition :
    supportsLaw .contactAtlas .affineAtlasTransition :=
  supportsLaw.atlas_affineAtlasTransition

theorem contactAtlas_has_inversionAtlasTransition :
    supportsLaw .contactAtlas .inversionAtlasTransition :=
  supportsLaw.atlas_inversionAtlasTransition

theorem chartOverlap_has_contactConformal :
    supportsLaw .heisenbergChartOverlap .chartOverlapContactConformal :=
  supportsLaw.chartOverlap_contactConformal

theorem chainCRCircle_has_finiteEquation :
    supportsLaw .chainCRCircle .chainFiniteEquation :=
  supportsLaw.chainCRCircle_finiteEquation

theorem chainCRCircle_has_target :
    supportsLaw .chainCRCircle .chainCRCircle :=
  supportsLaw.chainCRCircle_target

end UniversalHermitianClosureGeometryCH2
end Drk
