import Drk.Papers.NoFreeParameters.Basic

/-!
# No Free Parameters: Normalized Overlap

This file formalizes the early overlap layer of the FPL paper.  The analytic
holomorphy input is represented by a reusable certificate package, while the
consequences are structured: a holomorphic normalized overlap carries a
phase/contrast decomposition, and exact normalized coincidence is precisely
diagonal coincidence.
-/

namespace Drk
namespace NoFreeParameters

universe u

/-- A normalized overlap together with a concrete holomorphicity certificate.

The certificate type is intentionally abstract at this layer: concrete analytic
models can instantiate it with a Mathlib holomorphy statement, a chartwise
holomorphic extension, or a closed-form certificate.  The important point is
that FPL receives a witness object rather than an arbitrary proposition. -/
structure HolomorphicNormalizedOverlapData (P : ReproductionProblem.{u}) where
  normalizedOverlap : P.Point -> P.Point -> Complex
  holomorphicCertificate : Type u
  certificate : holomorphicCertificate

namespace HolomorphicNormalizedOverlapData

variable {P : ReproductionProblem.{u}} (H : HolomorphicNormalizedOverlapData P)

/-- The normalized overlap carries holomorphicity data. -/
def IsHolomorphic : Prop :=
  Nonempty H.holomorphicCertificate

/-- Extract a concrete holomorphicity certificate from the proposition wrapper. -/
noncomputable def holomorphicCertificateData (h : H.IsHolomorphic) :
    H.holomorphicCertificate :=
  Classical.choice h

/-- The stored certificate proves holomorphicity at this abstraction level. -/
theorem holomorphic : H.IsHolomorphic :=
  ⟨H.certificate⟩

/-- The stored certificate is available as concrete data. -/
def storedHolomorphicCertificate : H.holomorphicCertificate :=
  H.certificate

end HolomorphicNormalizedOverlapData

/-- A normalized overlap has been split into a phase factor and a contrast
profile. -/
structure PhaseContrastOverlapData (P : ReproductionProblem.{u}) where
  holomorphicOverlap : HolomorphicNormalizedOverlapData P
  phase : P.Point -> P.Point -> Complex
  contrast : P.Point -> P.Point -> ℝ
  contrastProfile : ℝ -> Complex
  phase_contrast_eq :
    ∀ z w : P.Point,
      holomorphicOverlap.normalizedOverlap z w =
        phase z w * contrastProfile (contrast z w)

namespace PhaseContrastOverlapData

variable {P : ReproductionProblem.{u}} (D : PhaseContrastOverlapData P)

/-- The normalized overlap underlying the phase/contrast decomposition. -/
def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.holomorphicOverlap.normalizedOverlap

/-- The stored holomorphic-overlap object has the same normalized-overlap
function exposed by the phase/contrast package. -/
theorem holomorphicOverlap_normalizedOverlap :
    D.holomorphicOverlap.normalizedOverlap = D.normalizedOverlap :=
  rfl

/-- The holomorphicity predicate exposed by the stored normalized-overlap
certificate. -/
def Holomorphic : Prop :=
  D.holomorphicOverlap.IsHolomorphic

/-- Extract a concrete holomorphicity certificate for the underlying
normalized overlap. -/
noncomputable def holomorphicCertificateData (h : D.Holomorphic) :
    D.holomorphicOverlap.holomorphicCertificate :=
  D.holomorphicOverlap.holomorphicCertificateData h

/-- Phase/contrast compatibility for the normalized overlap. -/
def PhaseContrastCompatible : Prop :=
  ∀ z w : P.Point,
    D.normalizedOverlap z w = D.phase z w * D.contrastProfile (D.contrast z w)

/-- The stored phase/contrast decomposition as a pointwise rewrite. -/
theorem normalizedOverlap_eq_phaseContrast (z w : P.Point) :
    D.normalizedOverlap z w = D.phase z w * D.contrastProfile (D.contrast z w) :=
  D.phase_contrast_eq z w

/-- FPL 2.1: holomorphic normalized-overlap data supplies phase/contrast
compatibility. -/
theorem holomorphicity_phase_contrast_compatibility
    (_h : D.Holomorphic) :
    D.PhaseContrastCompatible :=
  D.phase_contrast_eq

/-- The stored holomorphy certificate and phase/contrast decomposition supply
compatibility without reopening the holomorphicity wrapper. -/
theorem stored_phase_contrast_compatibility :
    D.PhaseContrastCompatible :=
  D.holomorphicity_phase_contrast_compatibility D.holomorphicOverlap.holomorphic

/-- The stored holomorphy proof is available to downstream overlap arguments. -/
theorem holomorphic : D.Holomorphic :=
  D.holomorphicOverlap.holomorphic

/-- The stored holomorphy certificate is available to downstream overlap
arguments as concrete data. -/
def storedHolomorphicCertificate :
    D.holomorphicOverlap.holomorphicCertificate :=
  D.holomorphicOverlap.storedHolomorphicCertificate

end PhaseContrastOverlapData

/-- Kernel-normalized overlap data from a concrete nonzero denominator.

The intended symmetric denominator in the paper is `sqrt (K z z * K w w)`;
this interface records exactly the algebra FPL needs at this stage: the
denominator is never zero and agrees with the kernel diagonal on diagonal
pairs.  Concrete analytic models can later instantiate it with their preferred
square-root branch or with another equivalent normalization. -/
structure KernelNormalizedOverlapData (P : ReproductionProblem.{u}) where
  denominator : P.Point -> P.Point -> Complex
  denominator_ne_zero :
    ∀ z w : P.Point, denominator z w ≠ 0
  denominator_diag_eq_kernel_diag :
    ∀ z : P.Point, denominator z z = P.Kernel z z

namespace KernelNormalizedOverlapData

variable {P : ReproductionProblem.{u}} (D : KernelNormalizedOverlapData P)

/-- The normalized overlap determined by the denominator package. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  fun z w => P.Kernel z w / D.denominator z w

/-- Pointwise kernel-over-denominator formula for the normalized overlap. -/
theorem normalizedOverlap_eq_kernel_div_denominator (z w : P.Point) :
    D.normalizedOverlap z w = P.Kernel z w / D.denominator z w :=
  rfl

/-- The denominator is nonzero on the diagonal. -/
theorem denominator_diag_ne_zero (z : P.Point) :
    D.denominator z z ≠ 0 :=
  D.denominator_ne_zero z z

/-- The kernel diagonal is nonzero whenever the normalizing denominator agrees
with it on the diagonal. -/
theorem kernel_diag_ne_zero (D : KernelNormalizedOverlapData P) (z : P.Point) :
    P.Kernel z z ≠ 0 := by
  rw [← D.denominator_diag_eq_kernel_diag z]
  exact D.denominator_diag_ne_zero z

/-- The normalized overlap has diagonal value `1`. -/
@[simp]
theorem normalizedOverlap_diag_eq_one (z : P.Point) :
    D.normalizedOverlap z z = 1 := by
  unfold normalizedOverlap
  rw [D.denominator_diag_eq_kernel_diag z]
  exact div_self (kernel_diag_ne_zero D z)

/-- A left-diagonal denominator gives a normalized overlap package from only
nonzero kernel diagonal values.  This is a lightweight algebraic constructor;
models needing the symmetric square-root denominator should instantiate
`KernelNormalizedOverlapData` directly. -/
noncomputable def ofKernelDiagonalNonzero
    (hdiag : ∀ z : P.Point, P.Kernel z z ≠ 0) :
    KernelNormalizedOverlapData P where
  denominator z _w := P.Kernel z z
  denominator_ne_zero z _w := hdiag z
  denominator_diag_eq_kernel_diag _z := rfl

/-- Euclidean closed-form power-law data supplies the nonzero diagonal needed
for a kernel-normalized overlap package. -/
noncomputable def ofClosedFormEuclideanBall
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    KernelNormalizedOverlapData P :=
  ofKernelDiagonalNonzero
    (fun z =>
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero
        D z)

/-- The closed-form Euclidean overlap uses the reproduction kernel diagonal as
its lightweight denominator. -/
theorem ofClosedFormEuclideanBall_denominator
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall D).denominator z w = P.Kernel z z :=
  rfl

/-- The normalized overlap induced by closed-form Euclidean data is the kernel
divided by the left diagonal value. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall D).normalizedOverlap z w =
      P.Kernel z w / P.Kernel z z :=
  rfl

/-- The normalized overlap induced by closed-form Euclidean data is the
closed-form model kernel divided by its left diagonal value. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall D).normalizedOverlap z w =
      D.modelKernel z w / D.modelKernel z z := by
  rw [ofClosedFormEuclideanBall_normalizedOverlap_eq]
  rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]

/-- The closed-form Euclidean normalized overlap as a ratio of the Hermitian
power-law numerator and its diagonal denominator. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq_powerLawRatio
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall D).normalizedOverlap z w =
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify w)) ^
        (-(D.exponent : Int))) /
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify z)) ^
        (-(D.exponent : Int))) := by
  rw [ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div]
  rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq]
  rfl

/-- The closed-form Euclidean normalized overlap has diagonal value one. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_diag_eq_one
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    (ofClosedFormEuclideanBall D).normalizedOverlap z z = 1 :=
  (ofClosedFormEuclideanBall D).normalizedOverlap_diag_eq_one z

/-- The lightweight left-diagonal closed-form normalization is identically one
along the center row.

This is a useful guardrail: exact coincidence cannot be derived from this
constructor alone on a nontrivial ball. A genuinely diagonal coincidence
theorem must use a stronger normalization package or carry the analytic
coincidence criterion explicitly. -/
@[simp]
theorem ofClosedFormEuclideanBall_normalizedOverlap_center_left
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (w : P.Point) :
    (ofClosedFormEuclideanBall D).normalizedOverlap D.center w = 1 := by
  rw [ofClosedFormEuclideanBall_normalizedOverlap_eq]
  simp

/-- Any exact-coincidence criterion supplied for the lightweight left-diagonal
closed-form normalization forces every point to equal the Euclidean center. -/
theorem ofClosedFormEuclideanBall_exact_coincidence_forces_center_eq
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (ofClosedFormEuclideanBall D).normalizedOverlap z w = 1 -> z = w)
    (w : P.Point) :
    D.center = w :=
  exact_coincidence D.center w
    (ofClosedFormEuclideanBall_normalizedOverlap_center_left D w)

/-- The lightweight left-diagonal closed-form exact-coincidence criterion
collapses the whole point carrier to a subsingleton. -/
theorem ofClosedFormEuclideanBall_exact_coincidence_subsingleton
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (ofClosedFormEuclideanBall D).normalizedOverlap z w = 1 -> z = w) :
    Subsingleton P.Point := by
  refine ⟨fun z w => ?_⟩
  have hz : D.center = z :=
    ofClosedFormEuclideanBall_exact_coincidence_forces_center_eq
      D exact_coincidence z
  have hw : D.center = w :=
    ofClosedFormEuclideanBall_exact_coincidence_forces_center_eq
      D exact_coincidence w
  exact hz.symm.trans hw

/-- Use a kernel-normalized overlap as holomorphic normalized-overlap data once
the analytic layer supplies a concrete holomorphy certificate. -/
noncomputable def toHolomorphicNormalizedOverlapData
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate) :
    HolomorphicNormalizedOverlapData P where
  normalizedOverlap := D.normalizedOverlap
  holomorphicCertificate := holomorphicCertificate
  certificate := certificate

/-- Converting kernel-normalized overlap to holomorphic overlap preserves the
normalized-overlap function. -/
theorem toHolomorphicNormalizedOverlapData_normalizedOverlap
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate) :
    (D.toHolomorphicNormalizedOverlapData holomorphicCertificate certificate).normalizedOverlap =
      D.normalizedOverlap :=
  rfl

/-- Converting kernel-normalized overlap to holomorphic overlap retains the
provided holomorphy certificate. -/
theorem toHolomorphicNormalizedOverlapData_holomorphic
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate) :
    (D.toHolomorphicNormalizedOverlapData holomorphicCertificate certificate).IsHolomorphic :=
  HolomorphicNormalizedOverlapData.holomorphic
    (D.toHolomorphicNormalizedOverlapData holomorphicCertificate certificate)

/-- Converting kernel-normalized overlap to holomorphic overlap retains the
provided certificate as concrete data. -/
theorem toHolomorphicNormalizedOverlapData_storedHolomorphicCertificate
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate) :
    (D.toHolomorphicNormalizedOverlapData holomorphicCertificate
      certificate).storedHolomorphicCertificate = certificate :=
  rfl

/-- Use a kernel-normalized overlap as phase/contrast overlap data once the
analytic layer supplies holomorphy and phase/contrast certificates. -/
noncomputable def toPhaseContrastOverlapData
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    PhaseContrastOverlapData P where
  holomorphicOverlap :=
    D.toHolomorphicNormalizedOverlapData holomorphicCertificate certificate
  phase := phase
  contrast := contrast
  contrastProfile := contrastProfile
  phase_contrast_eq := phase_contrast_eq

/-- Converting kernel-normalized overlap to phase/contrast data preserves the
normalized-overlap function. -/
theorem toPhaseContrastOverlapData_normalizedOverlap
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).normalizedOverlap =
      D.normalizedOverlap :=
  rfl

/-- Converting kernel-normalized overlap to phase/contrast data retains the
intermediate holomorphic-overlap object definitionally. -/
theorem toPhaseContrastOverlapData_holomorphicOverlap
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).holomorphicOverlap =
      D.toHolomorphicNormalizedOverlapData holomorphicCertificate certificate :=
  rfl

/-- The retained holomorphic-overlap object in the phase/contrast package uses
the kernel-normalized overlap function. -/
theorem toPhaseContrastOverlapData_holomorphicOverlap_normalizedOverlap
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile
      phase_contrast_eq).holomorphicOverlap.normalizedOverlap =
      D.normalizedOverlap :=
  rfl

/-- Converting kernel-normalized overlap to phase/contrast data retains the
provided phase function. -/
@[simp]
theorem toPhaseContrastOverlapData_phase
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).phase =
      phase :=
  rfl

/-- Converting kernel-normalized overlap to phase/contrast data retains the
provided contrast coordinate. -/
@[simp]
theorem toPhaseContrastOverlapData_contrast
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).contrast =
      contrast :=
  rfl

/-- Converting kernel-normalized overlap to phase/contrast data retains the
provided contrast profile. -/
@[simp]
theorem toPhaseContrastOverlapData_contrastProfile
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).contrastProfile =
      contrastProfile :=
  rfl

/-- The phase/contrast package built from kernel-normalized overlap retains the
supplied pointwise phase/contrast rewrite. -/
theorem toPhaseContrastOverlapData_normalizedOverlap_eq_phaseContrast
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w))
    (z w : P.Point) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).normalizedOverlap z w =
        phase z w * contrastProfile (contrast z w) :=
  phase_contrast_eq z w

/-- Converting kernel-normalized overlap to phase/contrast data retains the
provided holomorphy certificate. -/
theorem toPhaseContrastOverlapData_holomorphic
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).Holomorphic :=
  PhaseContrastOverlapData.holomorphic
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq)

/-- Converting kernel-normalized overlap to phase/contrast data retains the
provided holomorphy certificate as concrete data. -/
theorem toPhaseContrastOverlapData_storedHolomorphicCertificate
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).storedHolomorphicCertificate =
        certificate :=
  rfl

/-- The retained intermediate holomorphic-overlap object stores the supplied
holomorphy certificate as concrete data. -/
theorem toPhaseContrastOverlapData_holomorphicOverlap_storedHolomorphicCertificate
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile
      phase_contrast_eq).holomorphicOverlap.storedHolomorphicCertificate =
        certificate :=
  rfl

/-- Converting kernel-normalized overlap to phase/contrast data exposes the
stored phase/contrast compatibility rewrite. -/
theorem toPhaseContrastOverlapData_compatible
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).PhaseContrastCompatible :=
  PhaseContrastOverlapData.holomorphicity_phase_contrast_compatibility
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq)
    ((D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).holomorphic)

/-- Converting kernel-normalized overlap to phase/contrast data exposes
compatibility directly from the stored certificates. -/
theorem toPhaseContrastOverlapData_stored_compatible
    (holomorphicCertificate : Type u) (certificate : holomorphicCertificate)
    (phase : P.Point -> P.Point -> Complex)
    (contrast : P.Point -> P.Point -> ℝ)
    (contrastProfile : ℝ -> Complex)
    (phase_contrast_eq :
      ∀ z w : P.Point,
        D.normalizedOverlap z w =
          phase z w * contrastProfile (contrast z w)) :
    (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
      contrast contrastProfile phase_contrast_eq).PhaseContrastCompatible :=
  (D.toPhaseContrastOverlapData holomorphicCertificate certificate phase
    contrast contrastProfile phase_contrast_eq).stored_phase_contrast_compatibility

end KernelNormalizedOverlapData

/-- A kernel-normalized overlap whose denominator is symmetric in the two
points.

This is the correct formal home for the paper's balanced normalized overlap
(`K(z,w)` divided by a two-sided diagonal normalization). It avoids using the
left-diagonal closed-form constructor, whose center row is identically one. -/
structure BalancedKernelNormalizedOverlapData (P : ReproductionProblem.{u}) where
  overlap : KernelNormalizedOverlapData P
  denominator_comm :
    ∀ z w : P.Point, overlap.denominator z w = overlap.denominator w z

namespace BalancedKernelNormalizedOverlapData

variable {P : ReproductionProblem.{u}} (D : BalancedKernelNormalizedOverlapData P)

/-- The underlying kernel-normalized overlap package. -/
def toKernelNormalizedOverlapData : KernelNormalizedOverlapData P :=
  D.overlap

/-- The balanced denominator. -/
def denominator : P.Point -> P.Point -> Complex :=
  D.overlap.denominator

/-- The normalized overlap determined by the balanced denominator. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.overlap.normalizedOverlap

/-- The balanced normalized overlap is still kernel divided by the stored
denominator. -/
theorem normalizedOverlap_eq_kernel_div_denominator (z w : P.Point) :
    D.normalizedOverlap z w = P.Kernel z w / D.denominator z w :=
  rfl

/-- The balanced denominator is nonzero. -/
theorem denominator_ne_zero (z w : P.Point) :
    D.denominator z w ≠ 0 :=
  D.overlap.denominator_ne_zero z w

/-- The balanced denominator agrees with the kernel diagonal on diagonal
pairs. -/
theorem denominator_diag_eq_kernel_diag (z : P.Point) :
    D.denominator z z = P.Kernel z z :=
  D.overlap.denominator_diag_eq_kernel_diag z

/-- The balanced denominator is symmetric in its two point arguments. -/
theorem denominator_comm' (z w : P.Point) :
    D.denominator z w = D.denominator w z :=
  D.denominator_comm z w

/-- The balanced normalized overlap has diagonal value one. -/
theorem normalizedOverlap_diag_eq_one (z : P.Point) :
    D.normalizedOverlap z z = 1 :=
  D.overlap.normalizedOverlap_diag_eq_one z

/-- The projection to a plain kernel-normalized overlap keeps the normalized
overlap function. -/
theorem toKernelNormalizedOverlapData_normalizedOverlap :
    D.toKernelNormalizedOverlapData.normalizedOverlap = D.normalizedOverlap :=
  rfl

end BalancedKernelNormalizedOverlapData

/-- Constructor for balanced kernel-normalized overlap data from an existing
denominator package and a symmetry proof. -/
def balancedKernelNormalizedOverlapData
    {P : ReproductionProblem.{u}}
    (overlap : KernelNormalizedOverlapData P)
    (denominator_comm :
      ∀ z w : P.Point, overlap.denominator z w = overlap.denominator w z) :
    BalancedKernelNormalizedOverlapData P where
  overlap := overlap
  denominator_comm := denominator_comm

@[simp]
theorem balancedKernelNormalizedOverlapData_overlap
    {P : ReproductionProblem.{u}}
    (overlap : KernelNormalizedOverlapData P)
    (denominator_comm :
      ∀ z w : P.Point, overlap.denominator z w = overlap.denominator w z) :
    (balancedKernelNormalizedOverlapData overlap denominator_comm).overlap =
      overlap :=
  rfl

@[simp]
theorem balancedKernelNormalizedOverlapData_denominator_comm
    {P : ReproductionProblem.{u}}
    (overlap : KernelNormalizedOverlapData P)
    (denominator_comm :
      ∀ z w : P.Point, overlap.denominator z w = overlap.denominator w z) :
    (balancedKernelNormalizedOverlapData
      overlap denominator_comm).denominator_comm = denominator_comm :=
  rfl

/-- Kernel-normalized overlap together with the analytic phase/contrast data
needed by FPL 2.1 and 2.5.

This package keeps the denominator construction, holomorphy certificate, phase,
contrast coordinate, contrast profile, and pointwise phase/contrast rewrite as
one object.  Later layers can therefore consume a single structured overlap
witness instead of rebuilding a long list of compatible arguments. -/
structure KernelPhaseContrastOverlapData (P : ReproductionProblem.{u}) where
  kernelOverlap : KernelNormalizedOverlapData P
  holomorphicCertificate : Type u
  certificate : holomorphicCertificate
  phase : P.Point -> P.Point -> Complex
  contrast : P.Point -> P.Point -> ℝ
  contrastProfile : ℝ -> Complex
  phase_contrast_eq :
    ∀ z w : P.Point,
      kernelOverlap.normalizedOverlap z w =
        phase z w * contrastProfile (contrast z w)

namespace KernelPhaseContrastOverlapData

variable {P : ReproductionProblem.{u}} (D : KernelPhaseContrastOverlapData P)

/-- The normalized overlap carried by the structured package. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.kernelOverlap.normalizedOverlap

/-- The stored holomorphic normalized-overlap object. -/
noncomputable def holomorphicOverlap :
    HolomorphicNormalizedOverlapData P :=
  D.kernelOverlap.toHolomorphicNormalizedOverlapData
    D.holomorphicCertificate D.certificate

/-- The stored phase/contrast overlap object. -/
noncomputable def toPhaseContrastOverlapData :
    PhaseContrastOverlapData P :=
  D.kernelOverlap.toPhaseContrastOverlapData
    D.holomorphicCertificate D.certificate
    D.phase D.contrast D.contrastProfile D.phase_contrast_eq

/-- Projection to phase/contrast data keeps the kernel-normalized overlap. -/
theorem toPhaseContrastOverlapData_normalizedOverlap :
    D.toPhaseContrastOverlapData.normalizedOverlap = D.normalizedOverlap :=
  rfl

/-- Projection to phase/contrast data keeps the stored holomorphic-overlap
object. -/
theorem toPhaseContrastOverlapData_holomorphicOverlap :
    D.toPhaseContrastOverlapData.holomorphicOverlap = D.holomorphicOverlap :=
  rfl

/-- Projection to phase/contrast data keeps the supplied phase function. -/
@[simp]
theorem toPhaseContrastOverlapData_phase :
    D.toPhaseContrastOverlapData.phase = D.phase :=
  rfl

/-- Projection to phase/contrast data keeps the supplied contrast coordinate. -/
@[simp]
theorem toPhaseContrastOverlapData_contrast :
    D.toPhaseContrastOverlapData.contrast = D.contrast :=
  rfl

/-- Projection to phase/contrast data keeps the supplied contrast profile. -/
@[simp]
theorem toPhaseContrastOverlapData_contrastProfile :
    D.toPhaseContrastOverlapData.contrastProfile = D.contrastProfile :=
  rfl

/-- The structured package exposes the pointwise phase/contrast rewrite. -/
theorem normalizedOverlap_eq_phaseContrast (z w : P.Point) :
    D.normalizedOverlap z w =
      D.phase z w * D.contrastProfile (D.contrast z w) :=
  D.phase_contrast_eq z w

/-- The phase/contrast projection is holomorphic in the stored certificate
sense. -/
theorem holomorphic :
    D.toPhaseContrastOverlapData.Holomorphic :=
  D.toPhaseContrastOverlapData.holomorphic

/-- The stored holomorphy certificate is available as concrete data. -/
theorem storedHolomorphicCertificate :
    D.toPhaseContrastOverlapData.storedHolomorphicCertificate =
      D.certificate :=
  rfl

/-- The structured package directly exposes phase/contrast compatibility. -/
theorem phaseContrastCompatible :
    D.toPhaseContrastOverlapData.PhaseContrastCompatible :=
  D.toPhaseContrastOverlapData.stored_phase_contrast_compatibility

/-- The kernel-normalized overlap still has diagonal value one. -/
theorem normalizedOverlap_diag_eq_one (z : P.Point) :
    D.normalizedOverlap z z = 1 :=
  D.kernelOverlap.normalizedOverlap_diag_eq_one z

/-- Build structured phase/contrast data from closed-form Euclidean power-law
data.  The closed form supplies the normalized-overlap denominator; the
analytic layer supplies the holomorphy and phase/contrast certificates. -/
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
          phase z w * contrastProfile (contrast z w)) :
    KernelPhaseContrastOverlapData P where
  kernelOverlap := KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm
  holomorphicCertificate := holomorphicCertificate
  certificate := certificate
  phase := phase
  contrast := contrast
  contrastProfile := contrastProfile
  phase_contrast_eq := phase_contrast_eq

/-- The closed-form Euclidean structured package keeps the closed-form
kernel-normalized overlap. -/
theorem ofClosedFormEuclideanBall_kernelOverlap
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).kernelOverlap =
      KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm :=
  rfl

/-- The closed-form Euclidean structured package keeps the closed-form
normalized-overlap function. -/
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).normalizedOverlap =
      (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap :=
  rfl

/-- The closed-form Euclidean structured package keeps the supplied phase
function. -/
@[simp]
theorem ofClosedFormEuclideanBall_phase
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).phase = phase :=
  rfl

/-- The closed-form Euclidean structured package keeps the supplied contrast
coordinate. -/
@[simp]
theorem ofClosedFormEuclideanBall_contrast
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).contrast = contrast :=
  rfl

/-- The closed-form Euclidean structured package keeps the supplied contrast
profile. -/
@[simp]
theorem ofClosedFormEuclideanBall_contrastProfile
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).contrastProfile =
      contrastProfile :=
  rfl

/-- The closed-form Euclidean structured package is holomorphic in the stored
certificate sense. -/
theorem ofClosedFormEuclideanBall_holomorphic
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).toPhaseContrastOverlapData.Holomorphic :=
  (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
    phase contrast contrastProfile phase_contrast_eq).holomorphic

/-- The closed-form Euclidean structured package keeps the supplied
holomorphy certificate as concrete data. -/
theorem ofClosedFormEuclideanBall_storedHolomorphicCertificate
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile
      phase_contrast_eq).toPhaseContrastOverlapData.storedHolomorphicCertificate =
        certificate :=
  rfl

/-- The closed-form Euclidean structured package exposes the supplied
pointwise phase/contrast rewrite. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq_phaseContrast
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
    (z w : P.Point) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).normalizedOverlap z w =
      phase z w * contrastProfile (contrast z w) :=
  phase_contrast_eq z w

/-- The closed-form Euclidean structured package carries phase/contrast
compatibility directly. -/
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
          phase z w * contrastProfile (contrast z w)) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).toPhaseContrastOverlapData.PhaseContrastCompatible := by
  intro z w
  exact phase_contrast_eq z w

/-- The closed-form Euclidean structured package carries diagonal normalized
value one. -/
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
    (z : P.Point) :
    (ofClosedFormEuclideanBall closedForm holomorphicCertificate certificate
      phase contrast contrastProfile phase_contrast_eq).normalizedOverlap z z = 1 :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_diag_eq_one
    closedForm z

end KernelPhaseContrastOverlapData

/-- Exact normalized coincidence data.

The value `diagonalValue` is the normalized coincidence value.  The two fields
say respectively that diagonal pairs have this value and that no off-diagonal
pair has it. -/
structure ExactNormalizedCoincidenceData (P : ReproductionProblem.{u}) where
  normalizedOverlap : P.Point -> P.Point -> Complex
  diagonalValue : Complex
  diagonal_value :
    ∀ z : P.Point, normalizedOverlap z z = diagonalValue
  exact_coincidence :
    ∀ z w : P.Point, normalizedOverlap z w = diagonalValue -> z = w

namespace ExactNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}} (D : ExactNormalizedCoincidenceData P)

/-- The normalized coincidence locus is diagonal. -/
def IsDiagonalCoincidence : Prop :=
  ∀ z w : P.Point, D.normalizedOverlap z w = D.diagonalValue -> z = w

/-- FPL 2.3: exact normalized coincidence is diagonal. -/
theorem exact_normalized_coincidence_is_diagonal :
    D.IsDiagonalCoincidence :=
  D.exact_coincidence

/-- Diagonal pairs realize the normalized coincidence value. -/
theorem diagonal_coincidence (z : P.Point) :
    D.normalizedOverlap z z = D.diagonalValue :=
  D.diagonal_value z

/-- FPL 2.4: normalized coincidence is equivalent to diagonal equality. -/
theorem normalized_coincidence_iff_diagonal (z w : P.Point) :
    D.normalizedOverlap z w = D.diagonalValue ↔ z = w := by
  constructor
  · exact D.exact_coincidence z w
  · intro h
    cases h
    exact D.diagonal_value z

/-- Off-diagonal pairs cannot realize the normalized coincidence value. -/
theorem offDiagonal_ne_diagonalValue {z w : P.Point} (hzw : z ≠ w) :
    D.normalizedOverlap z w ≠ D.diagonalValue := by
  intro h
  exact hzw (D.exact_coincidence z w h)

end ExactNormalizedCoincidenceData

/-- Exact normalized coincidence, with the diagonal normalization proved from a
kernel-normalized overlap denominator. -/
structure KernelNormalizedCoincidenceData (P : ReproductionProblem.{u}) where
  overlap : KernelNormalizedOverlapData P
  exact_coincidence :
    ∀ z w : P.Point, overlap.normalizedOverlap z w = 1 -> z = w

namespace KernelNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}} (D : KernelNormalizedCoincidenceData P)

/-- The normalized overlap underlying the coincidence package. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.overlap.normalizedOverlap

/-- Diagonal pairs have normalized value `1`. -/
theorem diagonal_value (z : P.Point) :
    D.normalizedOverlap z z = 1 :=
  D.overlap.normalizedOverlap_diag_eq_one z

/-- Kernel-normalized coincidence data gives the generic exact normalized
coincidence package, with diagonal value proved rather than supplied. -/
noncomputable def toExactNormalizedCoincidenceData :
    ExactNormalizedCoincidenceData P where
  normalizedOverlap := D.normalizedOverlap
  diagonalValue := 1
  diagonal_value := D.diagonal_value
  exact_coincidence := D.exact_coincidence

/-- Projection to generic exact-coincidence data keeps the normalized overlap. -/
theorem toExactNormalizedCoincidenceData_normalizedOverlap :
    D.toExactNormalizedCoincidenceData.normalizedOverlap = D.normalizedOverlap :=
  rfl

/-- Projection to generic exact-coincidence data uses diagonal value one. -/
theorem toExactNormalizedCoincidenceData_diagonalValue :
    D.toExactNormalizedCoincidenceData.diagonalValue = 1 :=
  rfl

/-- Kernel-normalized coincidence data proves that the normalized coincidence
locus is diagonal. -/
theorem exact_normalized_coincidence_is_diagonal :
    D.toExactNormalizedCoincidenceData.IsDiagonalCoincidence :=
  D.toExactNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal

/-- Kernel-normalized coincidence data gives the exact diagonal/off-diagonal
criterion at normalized value `1`. -/
theorem normalized_coincidence_iff_diagonal (z w : P.Point) :
    D.normalizedOverlap z w = 1 ↔ z = w :=
  D.toExactNormalizedCoincidenceData.normalized_coincidence_iff_diagonal z w

/-- Off-diagonal pairs cannot realize normalized coincidence value `1`. -/
theorem offDiagonal_ne_one {z w : P.Point} (hzw : z ≠ w) :
    D.normalizedOverlap z w ≠ 1 :=
  D.toExactNormalizedCoincidenceData.offDiagonal_ne_diagonalValue hzw

/-- Closed-form Euclidean data supplies the lightweight left-diagonal
normalized-overlap denominator for an exact-coincidence package.

The exact-coincidence criterion is carried explicitly: the center-row theorem
above records that it cannot be derived from this denominator alone on a
nontrivial ball. -/
noncomputable def ofClosedFormEuclideanBall
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    KernelNormalizedCoincidenceData P where
  overlap := KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm
  exact_coincidence := exact_coincidence

/-- The exact-coincidence package built from closed-form Euclidean data keeps
the closed-form normalized overlap. -/
theorem ofClosedFormEuclideanBall_overlap
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).overlap =
      KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm :=
  rfl

/-- Closed-form Euclidean exact coincidence has diagonal value one. -/
theorem ofClosedFormEuclideanBall_diagonal_value
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z : P.Point) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).normalizedOverlap z z = 1 :=
  (ofClosedFormEuclideanBall closedForm exact_coincidence).diagonal_value z

/-- The exact-coincidence package built from closed-form Euclidean data keeps
the kernel-over-left-diagonal normalized overlap formula. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).normalizedOverlap z w =
      P.Kernel z w / P.Kernel z z :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq
    closedForm z w

/-- The exact-coincidence package built from closed-form Euclidean data keeps
the model-kernel ratio formula. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).normalizedOverlap z w =
      closedForm.modelKernel z w / closedForm.modelKernel z z :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div
    closedForm z w

/-- The exact-coincidence package built from closed-form Euclidean data keeps
the concrete Hermitian power-law ratio formula. -/
theorem ofClosedFormEuclideanBall_normalizedOverlap_eq_powerLawRatio
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).normalizedOverlap z w =
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)) ^
        (-(closedForm.exponent : Int))) /
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify z)) ^
        (-(closedForm.exponent : Int))) :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq_powerLawRatio
    closedForm z w

/-- Closed-form Euclidean exact coincidence gives the diagonal criterion
directly at normalized value one. -/
theorem ofClosedFormEuclideanBall_normalized_coincidence_iff_diagonal
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).normalizedOverlap z w = 1 ↔
      z = w :=
  (ofClosedFormEuclideanBall closedForm exact_coincidence).normalized_coincidence_iff_diagonal
    z w

/-- Closed-form Euclidean exact coincidence excludes normalized value one off
the diagonal. -/
theorem ofClosedFormEuclideanBall_offDiagonal_ne_one
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    {z w : P.Point} (hzw : z ≠ w) :
    (ofClosedFormEuclideanBall closedForm exact_coincidence).normalizedOverlap z w ≠ 1 :=
  (ofClosedFormEuclideanBall closedForm exact_coincidence).offDiagonal_ne_one hzw

end KernelNormalizedCoincidenceData

/-- Exact normalized coincidence for a balanced denominator.

The exact-coincidence proof is stored against the balanced normalized overlap,
so the package does not use the left-diagonal closed-form constructor. -/
structure BalancedKernelNormalizedCoincidenceData
    (P : ReproductionProblem.{u}) where
  balancedOverlap : BalancedKernelNormalizedOverlapData P
  exact_coincidence :
    ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w

namespace BalancedKernelNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}}
    (D : BalancedKernelNormalizedCoincidenceData P)

/-- The underlying plain kernel-normalized overlap. -/
def overlap : KernelNormalizedOverlapData P :=
  D.balancedOverlap.toKernelNormalizedOverlapData

/-- The balanced denominator. -/
def denominator : P.Point -> P.Point -> Complex :=
  D.balancedOverlap.denominator

/-- The normalized overlap carried by the balanced package. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.balancedOverlap.normalizedOverlap

/-- The balanced normalized overlap is kernel divided by its balanced
denominator. -/
theorem normalizedOverlap_eq_kernel_div_denominator (z w : P.Point) :
    D.normalizedOverlap z w = P.Kernel z w / D.denominator z w :=
  D.balancedOverlap.normalizedOverlap_eq_kernel_div_denominator z w

/-- The balanced denominator is symmetric. -/
theorem denominator_comm (z w : P.Point) :
    D.denominator z w = D.denominator w z :=
  D.balancedOverlap.denominator_comm' z w

/-- Diagonal pairs have normalized value one. -/
theorem diagonal_value (z : P.Point) :
    D.normalizedOverlap z z = 1 :=
  D.balancedOverlap.normalizedOverlap_diag_eq_one z

/-- Projection to kernel-normalized coincidence data. -/
noncomputable def toKernelNormalizedCoincidenceData :
    KernelNormalizedCoincidenceData P where
  overlap := D.overlap
  exact_coincidence := D.exact_coincidence

/-- Projection to exact normalized coincidence data. -/
noncomputable def toExactNormalizedCoincidenceData :
    ExactNormalizedCoincidenceData P :=
  D.toKernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData

/-- Projection to kernel-normalized coincidence data keeps the balanced
normalized overlap. -/
theorem toKernelNormalizedCoincidenceData_normalizedOverlap :
    D.toKernelNormalizedCoincidenceData.normalizedOverlap = D.normalizedOverlap :=
  rfl

/-- Balanced exact coincidence is diagonal. -/
theorem exact_normalized_coincidence_is_diagonal :
    D.toExactNormalizedCoincidenceData.IsDiagonalCoincidence :=
  D.toExactNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal

/-- Balanced exact coincidence gives the exact diagonal/off-diagonal
criterion at normalized value one. -/
theorem normalized_coincidence_iff_diagonal (z w : P.Point) :
    D.normalizedOverlap z w = 1 ↔ z = w :=
  D.toKernelNormalizedCoincidenceData.normalized_coincidence_iff_diagonal z w

/-- Off-diagonal pairs cannot realize balanced normalized value one. -/
theorem offDiagonal_ne_one {z w : P.Point} (hzw : z ≠ w) :
    D.normalizedOverlap z w ≠ 1 :=
  D.toKernelNormalizedCoincidenceData.offDiagonal_ne_one hzw

end BalancedKernelNormalizedCoincidenceData

/-- Constructor for balanced exact normalized coincidence. -/
noncomputable def balancedKernelNormalizedCoincidenceData
    {P : ReproductionProblem.{u}}
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    BalancedKernelNormalizedCoincidenceData P where
  balancedOverlap := balancedOverlap
  exact_coincidence := exact_coincidence

@[simp]
theorem balancedKernelNormalizedCoincidenceData_balancedOverlap
    {P : ReproductionProblem.{u}}
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    (balancedKernelNormalizedCoincidenceData
      balancedOverlap exact_coincidence).balancedOverlap = balancedOverlap :=
  rfl

@[simp]
theorem balancedKernelNormalizedCoincidenceData_exact_coincidence
    {P : ReproductionProblem.{u}}
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    (balancedKernelNormalizedCoincidenceData
      balancedOverlap exact_coincidence).exact_coincidence =
      exact_coincidence :=
  rfl

/-- Closed-form Euclidean normalized coincidence data.

The closed-form Euclidean kernel supplies the denominator and diagonal value.
This package keeps an analytic exact-coincidence witness together with the
closed-form data, so downstream FPL statements consume a single witness instead
of a closed-form object plus a loose proposition. -/
structure ClosedFormEuclideanNormalizedCoincidenceData
    (P : ReproductionProblem.{u}) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  exact_coincidence :
    ∀ z w : P.Point,
      (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
        z w = 1 -> z = w

namespace ClosedFormEuclideanNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}}
    (D : ClosedFormEuclideanNormalizedCoincidenceData P)

/-- The kernel-normalized overlap determined by the closed-form Euclidean
kernel. -/
noncomputable def overlap : KernelNormalizedOverlapData P :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall D.closedForm

/-- The kernel-normalized coincidence package determined by the closed-form
Euclidean data and stored exact-coincidence criterion. -/
noncomputable def toKernelNormalizedCoincidenceData :
    KernelNormalizedCoincidenceData P :=
  KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall
    D.closedForm D.exact_coincidence

/-- Projection to kernel-normalized coincidence data keeps the closed-form
overlap. -/
theorem toKernelNormalizedCoincidenceData_overlap :
    D.toKernelNormalizedCoincidenceData.overlap = D.overlap :=
  rfl

/-- The normalized overlap carried by the closed-form coincidence package. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.toKernelNormalizedCoincidenceData.normalizedOverlap

/-- The closed-form coincidence package keeps the kernel-over-left-diagonal
normalized-overlap formula. -/
theorem normalizedOverlap_eq (z w : P.Point) :
    D.normalizedOverlap z w = P.Kernel z w / P.Kernel z z :=
  KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalizedOverlap_eq
    D.closedForm D.exact_coincidence z w

/-- The closed-form coincidence package keeps the model-kernel ratio formula. -/
theorem normalizedOverlap_eq_modelKernel_div (z w : P.Point) :
    D.normalizedOverlap z w =
      D.closedForm.modelKernel z w / D.closedForm.modelKernel z z :=
  KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div
    D.closedForm D.exact_coincidence z w

/-- The closed-form coincidence package keeps the concrete Hermitian power-law
ratio formula. -/
theorem normalizedOverlap_eq_powerLawRatio (z w : P.Point) :
    D.normalizedOverlap z w =
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.closedForm.dimension
            (D.closedForm.identify z) (D.closedForm.identify w)) ^
        (-(D.closedForm.exponent : Int))) /
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.closedForm.dimension
            (D.closedForm.identify z) (D.closedForm.identify z)) ^
        (-(D.closedForm.exponent : Int))) :=
  KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalizedOverlap_eq_powerLawRatio
    D.closedForm D.exact_coincidence z w

/-- Diagonal pairs have normalized value one. -/
theorem diagonal_value (z : P.Point) :
    D.normalizedOverlap z z = 1 :=
  D.toKernelNormalizedCoincidenceData.diagonal_value z

/-- Projection to exact normalized coincidence data. -/
noncomputable def toExactNormalizedCoincidenceData :
    ExactNormalizedCoincidenceData P :=
  D.toKernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData

/-- The exact normalized coincidence package keeps the closed-form normalized
overlap. -/
theorem toExactNormalizedCoincidenceData_normalizedOverlap :
    D.toExactNormalizedCoincidenceData.normalizedOverlap = D.normalizedOverlap :=
  rfl

/-- Closed-form Euclidean normalized coincidence is diagonal. -/
theorem exact_normalized_coincidence_is_diagonal :
    D.toExactNormalizedCoincidenceData.IsDiagonalCoincidence :=
  D.toExactNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal

/-- The normalized coincidence criterion is exactly diagonal equality. -/
theorem normalized_coincidence_iff_diagonal (z w : P.Point) :
    D.normalizedOverlap z w = 1 ↔ z = w :=
  D.toKernelNormalizedCoincidenceData.normalized_coincidence_iff_diagonal z w

/-- Off-diagonal pairs cannot realize normalized value one. -/
theorem offDiagonal_ne_one {z w : P.Point} (hzw : z ≠ w) :
    D.normalizedOverlap z w ≠ 1 :=
  D.toKernelNormalizedCoincidenceData.offDiagonal_ne_one hzw

/-- The closed-form package inherits the center-row constancy of the
left-diagonal normalized overlap. -/
@[simp]
theorem normalizedOverlap_center_left (w : P.Point) :
    D.normalizedOverlap D.closedForm.center w = 1 :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_center_left
    D.closedForm w

/-- The stored exact-coincidence criterion for the left-diagonal closed-form
package forces every point to be the Euclidean center. -/
theorem exact_coincidence_forces_center_eq (w : P.Point) :
    D.closedForm.center = w :=
  D.exact_coincidence D.closedForm.center w
    (KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_center_left
      D.closedForm w)

/-- A left-diagonal closed-form coincidence package can only exist on a
subsingleton point carrier. -/
theorem point_subsingleton
    (D : ClosedFormEuclideanNormalizedCoincidenceData P) :
    Subsingleton P.Point :=
  KernelNormalizedOverlapData.ofClosedFormEuclideanBall_exact_coincidence_subsingleton
    D.closedForm D.exact_coincidence

end ClosedFormEuclideanNormalizedCoincidenceData

/-- Closed-form Euclidean normalized coincidence data using a balanced
denominator package.

This is the preferred closed-form carrier for the paper's exact normalized
coincidence claim: the closed-form kernel supplies the model, while the
balanced denominator and the analytic equality case are stored separately from
the lightweight left-diagonal constructor. -/
structure ClosedFormEuclideanBalancedNormalizedCoincidenceData
    (P : ReproductionProblem.{u}) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  balancedOverlap : BalancedKernelNormalizedOverlapData P
  exact_coincidence :
    ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w

namespace ClosedFormEuclideanBalancedNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}}
    (D : ClosedFormEuclideanBalancedNormalizedCoincidenceData P)

/-- The balanced exact-coincidence package determined by the stored data. -/
noncomputable def toBalancedKernelNormalizedCoincidenceData :
    BalancedKernelNormalizedCoincidenceData P :=
  balancedKernelNormalizedCoincidenceData
    D.balancedOverlap D.exact_coincidence

/-- The underlying plain kernel-normalized overlap. -/
def overlap : KernelNormalizedOverlapData P :=
  D.balancedOverlap.toKernelNormalizedOverlapData

/-- The balanced denominator. -/
def denominator : P.Point -> P.Point -> Complex :=
  D.balancedOverlap.denominator

/-- The balanced normalized overlap carried by the closed-form package. -/
noncomputable def normalizedOverlap : P.Point -> P.Point -> Complex :=
  D.balancedOverlap.normalizedOverlap

/-- The balanced denominator is symmetric. -/
theorem denominator_comm (z w : P.Point) :
    D.denominator z w = D.denominator w z :=
  D.balancedOverlap.denominator_comm' z w

/-- The balanced normalized overlap is kernel divided by the balanced
denominator. -/
theorem normalizedOverlap_eq_kernel_div_denominator (z w : P.Point) :
    D.normalizedOverlap z w = P.Kernel z w / D.denominator z w :=
  D.balancedOverlap.normalizedOverlap_eq_kernel_div_denominator z w

/-- The balanced normalized overlap is the closed-form model kernel divided by
the balanced denominator. -/
theorem normalizedOverlap_eq_modelKernel_div_denominator (z w : P.Point) :
    D.normalizedOverlap z w =
      D.closedForm.modelKernel z w / D.denominator z w := by
  rw [normalizedOverlap_eq_kernel_div_denominator]
  rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model
    D.closedForm]

/-- Diagonal pairs have balanced normalized value one. -/
theorem diagonal_value (z : P.Point) :
    D.normalizedOverlap z z = 1 :=
  D.balancedOverlap.normalizedOverlap_diag_eq_one z

/-- Projection to exact normalized coincidence data. -/
noncomputable def toExactNormalizedCoincidenceData :
    ExactNormalizedCoincidenceData P :=
  D.toBalancedKernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData

/-- Closed-form balanced normalized coincidence is diagonal. -/
theorem exact_normalized_coincidence_is_diagonal :
    D.toExactNormalizedCoincidenceData.IsDiagonalCoincidence :=
  D.toExactNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal

/-- The balanced normalized coincidence criterion is exactly diagonal
equality. -/
theorem normalized_coincidence_iff_diagonal (z w : P.Point) :
    D.normalizedOverlap z w = 1 ↔ z = w :=
  D.toBalancedKernelNormalizedCoincidenceData.normalized_coincidence_iff_diagonal
    z w

/-- Off-diagonal pairs cannot realize balanced normalized value one. -/
theorem offDiagonal_ne_one {z w : P.Point} (hzw : z ≠ w) :
    D.normalizedOverlap z w ≠ 1 :=
  D.toBalancedKernelNormalizedCoincidenceData.offDiagonal_ne_one hzw

end ClosedFormEuclideanBalancedNormalizedCoincidenceData

/-- Build the closed-form Euclidean balanced normalized-coincidence package
from closed-form kernel data, a balanced denominator, and an analytic
exact-coincidence witness. -/
noncomputable def closedFormEuclideanBalancedNormalizedCoincidenceData
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    ClosedFormEuclideanBalancedNormalizedCoincidenceData P where
  closedForm := closedForm
  balancedOverlap := balancedOverlap
  exact_coincidence := exact_coincidence

@[simp]
theorem closedFormEuclideanBalancedNormalizedCoincidenceData_closedForm
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    (closedFormEuclideanBalancedNormalizedCoincidenceData
      closedForm balancedOverlap exact_coincidence).closedForm = closedForm :=
  rfl

@[simp]
theorem closedFormEuclideanBalancedNormalizedCoincidenceData_balancedOverlap
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    (closedFormEuclideanBalancedNormalizedCoincidenceData
      closedForm balancedOverlap exact_coincidence).balancedOverlap =
      balancedOverlap :=
  rfl

@[simp]
theorem closedFormEuclideanBalancedNormalizedCoincidenceData_exact_coincidence
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (balancedOverlap : BalancedKernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, balancedOverlap.normalizedOverlap z w = 1 -> z = w) :
    (closedFormEuclideanBalancedNormalizedCoincidenceData
      closedForm balancedOverlap exact_coincidence).exact_coincidence =
      exact_coincidence :=
  rfl

/-- Build the closed-form Euclidean normalized-coincidence package from the
closed-form kernel data and a supplied exact-coincidence witness. -/
noncomputable def closedFormEuclideanNormalizedCoincidenceData
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    ClosedFormEuclideanNormalizedCoincidenceData P where
  closedForm := closedForm
  exact_coincidence := exact_coincidence

/-- The constructed closed-form coincidence package retains the closed-form
Euclidean input. -/
@[simp]
theorem closedFormEuclideanNormalizedCoincidenceData_closedForm
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).closedForm = closedForm :=
  rfl

/-- The constructed closed-form coincidence package retains the stored
exact-coincidence criterion. -/
@[simp]
theorem closedFormEuclideanNormalizedCoincidenceData_exact_coincidence
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).exact_coincidence = exact_coincidence :=
  rfl

/-- The constructed closed-form coincidence package keeps the normalized
overlap determined by the closed-form Euclidean kernel. -/
theorem closedFormEuclideanNormalizedCoincidenceData_overlap
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).overlap =
      KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm :=
  rfl

/-- The constructed closed-form coincidence package projects to the
kernel-normalized coincidence package built from the same data. -/
theorem closedFormEuclideanNormalizedCoincidenceData_toKernelNormalizedCoincidenceData
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).toKernelNormalizedCoincidenceData =
      KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall
        closedForm exact_coincidence :=
  rfl

/-- The constructed closed-form coincidence package keeps the
kernel-over-left-diagonal normalized-overlap formula. -/
theorem closedFormEuclideanNormalizedCoincidenceData_normalizedOverlap_eq
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).normalizedOverlap z w =
      P.Kernel z w / P.Kernel z z :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).normalizedOverlap_eq z w

/-- The constructed closed-form coincidence package keeps the model-kernel
ratio formula. -/
theorem closedFormEuclideanNormalizedCoincidenceData_normalizedOverlap_eq_modelKernel_div
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).normalizedOverlap z w =
      closedForm.modelKernel z w / closedForm.modelKernel z z :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).normalizedOverlap_eq_modelKernel_div z w

/-- The constructed closed-form coincidence package keeps the concrete
Hermitian power-law normalized-overlap ratio. -/
theorem closedFormEuclideanNormalizedCoincidenceData_normalizedOverlap_eq_powerLawRatio
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).normalizedOverlap z w =
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension
            (closedForm.identify z) (closedForm.identify w)) ^
        (-(closedForm.exponent : Int))) /
      (((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension
            (closedForm.identify z) (closedForm.identify z)) ^
        (-(closedForm.exponent : Int))) :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).normalizedOverlap_eq_powerLawRatio z w

/-- The constructed closed-form coincidence package has diagonal normalized
value one. -/
theorem closedFormEuclideanNormalizedCoincidenceData_diagonal_value
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z : P.Point) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).normalizedOverlap z z = 1 :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).diagonal_value z

/-- The constructed closed-form coincidence package is diagonal at normalized
value one. -/
theorem closedFormEuclideanNormalizedCoincidenceData_exact_normalized_coincidence_is_diagonal
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).toExactNormalizedCoincidenceData.IsDiagonalCoincidence :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).exact_normalized_coincidence_is_diagonal

/-- The constructed closed-form coincidence package gives the exact
diagonal/off-diagonal criterion at normalized value one. -/
theorem closedFormEuclideanNormalizedCoincidenceData_normalized_coincidence_iff_diagonal
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    (z w : P.Point) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).normalizedOverlap z w = 1 ↔ z = w :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).normalized_coincidence_iff_diagonal z w

/-- The constructed closed-form coincidence package excludes normalized value
one off the diagonal. -/
theorem closedFormEuclideanNormalizedCoincidenceData_offDiagonal_ne_one
    {P : ReproductionProblem.{u}}
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (exact_coincidence :
      ∀ z w : P.Point,
        (KernelNormalizedOverlapData.ofClosedFormEuclideanBall closedForm).normalizedOverlap
          z w = 1 -> z = w)
    {z w : P.Point} (hzw : z ≠ w) :
    (closedFormEuclideanNormalizedCoincidenceData
      closedForm exact_coincidence).normalizedOverlap z w ≠ 1 :=
  (closedFormEuclideanNormalizedCoincidenceData
    closedForm exact_coincidence).offDiagonal_ne_one hzw

end NoFreeParameters
end Drk
