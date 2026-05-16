import Drk.Papers.NoFreeParameters.Overlap

/-!
# No Free Parameters: Euler Cancellation

This file records the algebraic core of FPL 2.5.  Once the normalized overlap is
compatible with its phase/contrast decomposition, the Euler defect on the
realized branch cancels identically.
-/

namespace Drk
namespace NoFreeParameters

universe u

/-- Euler-defect data on the realized branch.

The field `eulerDefect_eq_overlap_sub_phaseContrast` records the local
calculation of the Euler defect as the difference between the normalized overlap
and its phase/contrast expression. -/
structure EulerCancellationData (P : ReproductionProblem.{u}) where
  overlap : PhaseContrastOverlapData P
  realizedBranch : P.Point -> P.Point -> Prop
  eulerDefect : P.Point -> P.Point -> Complex
  eulerDefect_eq_overlap_sub_phaseContrast :
    ∀ z w : P.Point, realizedBranch z w ->
      eulerDefect z w =
        overlap.normalizedOverlap z w -
          overlap.phase z w * overlap.contrastProfile (overlap.contrast z w)

namespace EulerCancellationData

variable {P : ReproductionProblem.{u}}

/-- Build Euler-cancellation data from a phase/contrast overlap by defining the
Euler defect to be the overlap-minus-phase/contrast expression. -/
noncomputable def ofPhaseContrastOverlap
    (overlap : PhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    EulerCancellationData P where
  overlap := overlap
  realizedBranch := realizedBranch
  eulerDefect z w :=
    overlap.normalizedOverlap z w -
      overlap.phase z w * overlap.contrastProfile (overlap.contrast z w)
  eulerDefect_eq_overlap_sub_phaseContrast := by
    intro z w _hBranch
    rfl

/-- Build Euler-cancellation data from a structured kernel-normalized
phase/contrast package. -/
noncomputable def ofKernelPhaseContrastOverlapData
    (overlapData : KernelPhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    EulerCancellationData P :=
  ofPhaseContrastOverlap overlapData.toPhaseContrastOverlapData realizedBranch

/-- The structured-overlap Euler-cancellation constructor keeps the packaged
phase/contrast overlap. -/
theorem ofKernelPhaseContrastOverlapData_overlap
    (overlapData : KernelPhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelPhaseContrastOverlapData overlapData realizedBranch).overlap =
      overlapData.toPhaseContrastOverlapData :=
  rfl

/-- The structured-overlap Euler-cancellation constructor keeps the packaged
normalized-overlap function. -/
theorem ofKernelPhaseContrastOverlapData_normalizedOverlap
    (overlapData : KernelPhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelPhaseContrastOverlapData overlapData realizedBranch).overlap.normalizedOverlap =
      overlapData.normalizedOverlap :=
  rfl

/-- The structured-overlap Euler-cancellation constructor carries the packaged
phase/contrast compatibility proof. -/
theorem ofKernelPhaseContrastOverlapData_phaseContrastCompatible
    (overlapData : KernelPhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelPhaseContrastOverlapData overlapData realizedBranch).overlap.PhaseContrastCompatible :=
  overlapData.phaseContrastCompatible

/-- Build Euler-cancellation data directly from a kernel-normalized overlap,
once the analytic layer supplies holomorphy and phase/contrast certificates. -/
noncomputable def ofKernelNormalizedOverlap
    (kernelOverlap : KernelNormalizedOverlapData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        kernelOverlap.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    EulerCancellationData P :=
  ofKernelPhaseContrastOverlapData
    { kernelOverlap := kernelOverlap
      holomorphicCertificate := holomorphicCertificate
      certificate := certificate
      phase := phase
      contrast := contrast
      contrastProfile := contrastProfile
      phase_contrast_eq := phase_contrast_eq }
    realizedBranch

/-- The kernel-normalized Euler-cancellation constructor keeps the packaged
normalized-overlap function. -/
theorem ofKernelNormalizedOverlap_normalizedOverlap
    (kernelOverlap : KernelNormalizedOverlapData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        kernelOverlap.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelNormalizedOverlap kernelOverlap holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).overlap.normalizedOverlap =
      kernelOverlap.normalizedOverlap :=
  rfl

/-- The kernel-normalized Euler-cancellation constructor carries the supplied
phase/contrast compatibility proof. -/
theorem ofKernelNormalizedOverlap_phaseContrastCompatible
    (kernelOverlap : KernelNormalizedOverlapData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        kernelOverlap.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelNormalizedOverlap kernelOverlap holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).overlap.PhaseContrastCompatible := by
  intro z w
  exact phase_contrast_eq z w

/-- Build Euler-cancellation data directly from closed-form Euclidean
power-law data.  The closed form supplies the normalized-overlap denominator;
the analytic layer still supplies the holomorphy and phase/contrast
certificates. -/
noncomputable def ofClosedFormEuclideanBall
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    EulerCancellationData P :=
  ofKernelPhaseContrastOverlapData
    (KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall
      closedForm holomorphicCertificate certificate phase contrast
      contrastProfile phase_contrast_eq)
    realizedBranch

/-- The closed-form Euclidean Euler-cancellation constructor keeps the
closed-form normalized overlap. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).overlap.normalizedOverlap =
      (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap :=
  rfl

/-- The closed-form Euclidean Euler-cancellation constructor carries the
closed-form diagonal normalized-overlap value. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_diag_eq_one
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop)
    (z : P.Point) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).overlap.normalizedOverlap
      z z = 1 :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_diag_eq_one
    closedForm z

/-- The closed-form Euclidean Euler-cancellation constructor factors through
the structured kernel phase/contrast package. -/
theorem ofClosedFormEuclideanBall_overlapData
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).overlap =
      (KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall
        closedForm holomorphicCertificate certificate phase contrast
        contrastProfile phase_contrast_eq).toPhaseContrastOverlapData :=
  rfl

/-- The closed-form Euclidean Euler-cancellation constructor carries the
supplied phase/contrast compatibility proof. -/
theorem ofClosedFormEuclideanBall_phaseContrastCompatible
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).overlap.PhaseContrastCompatible :=
  (KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall
    closedForm holomorphicCertificate certificate phase contrast
    contrastProfile phase_contrast_eq).phaseContrastCompatible

variable (D : EulerCancellationData P)

/-- The Euler defect vanishes on the realized branch. -/
def VanishesOnRealizedBranch : Prop :=
  ∀ z w : P.Point, D.realizedBranch z w -> D.eulerDefect z w = 0

/-- Euler-cancellation data retains the holomorphicity certificate of its
phase/contrast overlap. -/
theorem holomorphic : D.overlap.Holomorphic :=
  D.overlap.holomorphic

/-- Euler-cancellation data exposes the stored holomorphy certificate as
concrete data. -/
def storedHolomorphicCertificate :
    D.overlap.holomorphicOverlap.holomorphicCertificate :=
  D.overlap.storedHolomorphicCertificate

/-- Euler-cancellation data retains phase/contrast compatibility as a reusable
proposition. -/
theorem phaseContrastCompatible : D.overlap.PhaseContrastCompatible :=
  D.overlap.stored_phase_contrast_compatibility

/-- On the realized branch, the Euler defect is the difference between the
normalized overlap and its phase/contrast expression. -/
theorem eulerDefect_eq_overlap_sub_phaseContrast_on_branch
    {z w : P.Point} (hBranch : D.realizedBranch z w) :
    D.eulerDefect z w =
      D.overlap.normalizedOverlap z w -
        D.overlap.phase z w *
          D.overlap.contrastProfile (D.overlap.contrast z w) :=
  D.eulerDefect_eq_overlap_sub_phaseContrast z w hBranch

/-- FPL 2.5: phase/contrast compatibility cancels the Euler defect on the
realized branch. -/
theorem euler_cancellation_from_phaseContrastCompatible
    (hCompat : D.overlap.PhaseContrastCompatible) :
    D.VanishesOnRealizedBranch := by
  intro z w hBranch
  rw [D.eulerDefect_eq_overlap_sub_phaseContrast z w hBranch,
    hCompat z w, sub_self]

/-- FPL 2.5: holomorphic phase/contrast data cancels the Euler defect on the
realized branch. -/
theorem euler_cancellation_on_realized_branch
    (hHol : D.overlap.Holomorphic) :
    D.VanishesOnRealizedBranch :=
  D.euler_cancellation_from_phaseContrastCompatible
    (D.overlap.holomorphicity_phase_contrast_compatibility hHol)

/-- The stored holomorphy proof gives the paper-facing cancellation theorem. -/
theorem euler_cancellation :
    D.VanishesOnRealizedBranch :=
  D.euler_cancellation_from_phaseContrastCompatible D.phaseContrastCompatible

/-- Named theorem form of Euler cancellation on the realized branch. -/
theorem vanishesOnRealizedBranch :
    D.VanishesOnRealizedBranch :=
  D.euler_cancellation

/-- Pointwise form of FPL 2.5 on the realized branch. -/
theorem eulerDefect_eq_zero
    {z w : P.Point} (hBranch : D.realizedBranch z w) :
    D.eulerDefect z w = 0 :=
  D.euler_cancellation z w hBranch

/-- The phase/contrast compatibility used by Euler cancellation as a pointwise
rewrite. -/
theorem normalizedOverlap_eq_phaseContrast (z w : P.Point) :
    D.overlap.normalizedOverlap z w =
      D.overlap.phase z w *
        D.overlap.contrastProfile (D.overlap.contrast z w) :=
  D.overlap.normalizedOverlap_eq_phaseContrast z w

/-- The phase/contrast Euler-cancellation constructor vanishes on the realized
branch immediately from the stored phase/contrast rewrite. -/
theorem ofPhaseContrastOverlap_vanishesOnRealizedBranch
    (overlap : PhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofPhaseContrastOverlap overlap realizedBranch).VanishesOnRealizedBranch :=
  (ofPhaseContrastOverlap overlap realizedBranch).euler_cancellation

/-- The structured-overlap Euler-cancellation constructor vanishes on the
realized branch immediately from the stored phase/contrast rewrite. -/
theorem ofKernelPhaseContrastOverlapData_vanishesOnRealizedBranch
    (overlapData : KernelPhaseContrastOverlapData P)
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelPhaseContrastOverlapData overlapData realizedBranch).VanishesOnRealizedBranch :=
  (ofKernelPhaseContrastOverlapData overlapData realizedBranch).euler_cancellation

/-- The kernel-normalized Euler-cancellation constructor vanishes on the
realized branch immediately from the supplied phase/contrast rewrite. -/
theorem ofKernelNormalizedOverlap_vanishesOnRealizedBranch
    (kernelOverlap : KernelNormalizedOverlapData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        kernelOverlap.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofKernelNormalizedOverlap kernelOverlap holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).VanishesOnRealizedBranch :=
  (ofKernelNormalizedOverlap kernelOverlap holomorphicCertificate certificate
    phase contrast contrastProfile phase_contrast_eq realizedBranch).euler_cancellation

/-- The closed-form Euclidean Euler-cancellation constructor vanishes on the
realized branch immediately from the supplied phase/contrast rewrite. -/
theorem ofClosedFormEuclideanBall_vanishesOnRealizedBranch
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w =
          phase z w * contrastProfile (contrast z w))
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq realizedBranch).VanishesOnRealizedBranch :=
  (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
    phase contrast contrastProfile phase_contrast_eq realizedBranch).euler_cancellation

end EulerCancellationData

end NoFreeParameters
end Drk
