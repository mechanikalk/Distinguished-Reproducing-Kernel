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
  unfold KernelNormalizedOverlapData.normalizedOverlap
  change P.Kernel D.center w / P.Kernel D.center D.center = 1
  rw [D.kernel_center_left w, D.kernel_center_center]
  norm_num

end KernelNormalizedOverlapData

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

namespace ExactNormalizedCoincidenceData

variable {P : ReproductionProblem.{u}}

/-- Kernel-normalized overlap data gives exact normalized coincidence once the
analytic equality case is supplied. -/
noncomputable def ofKernelNormalizedOverlap
    (overlap : KernelNormalizedOverlapData P)
    (exact_coincidence :
      ∀ z w : P.Point, overlap.normalizedOverlap z w = 1 -> z = w) :
    ExactNormalizedCoincidenceData P where
  normalizedOverlap := overlap.normalizedOverlap
  diagonalValue := 1
  diagonal_value := overlap.normalizedOverlap_diag_eq_one
  exact_coincidence := exact_coincidence

end ExactNormalizedCoincidenceData

/-- Closure-admissible kernel-state data.

This is the Lean source object matching the manuscript proof spine:
realized closure gives nonzero finite kernel states, a stable normalization,
the equality case for normalized overlap, and the logarithmic geometry.  The
fields are phrased only in the algebraic form consumed by FPL, so downstream
files do not depend on a particular Hilbert-space model of the states. -/
structure ClosureAdmissibleKernelStateData
    {P : ReproductionProblem.{u}} (realized : RealizedExactClosureData P) where
  denominator : P.Point -> P.Point -> Complex
  denominator_ne_zero :
    ∀ z w : P.Point, denominator z w ≠ 0
  denominator_diag_eq_kernel_diag :
    ∀ z : P.Point, denominator z z = P.Kernel z z
  cauchySchwarz_equality_case :
    ∀ z w : P.Point, P.Kernel z w / denominator z w = 1 -> z = w
  geometry : ReproductionGeometry P

namespace ClosureAdmissibleKernelStateData

variable {P : ReproductionProblem.{u}} {realized : RealizedExactClosureData P}

/-- Closure-admissible kernel states supply a kernel-normalized overlap package. -/
noncomputable def toKernelNormalizedOverlapData
    (D : ClosureAdmissibleKernelStateData realized) :
    KernelNormalizedOverlapData P where
  denominator := D.denominator
  denominator_ne_zero := D.denominator_ne_zero
  denominator_diag_eq_kernel_diag := D.denominator_diag_eq_kernel_diag

/-- The normalized overlap equality case follows from the closure-admissible
kernel-state equality case. -/
theorem exact_coincidence
    (D : ClosureAdmissibleKernelStateData realized) :
    ∀ z w : P.Point,
      D.toKernelNormalizedOverlapData.normalizedOverlap z w = 1 -> z = w := by
  intro z w h
  exact D.cauchySchwarz_equality_case z w h

/-- Closure-admissible kernel states force nonzero diagonal kernel values. -/
theorem kernel_diag_ne_zero
    (D : ClosureAdmissibleKernelStateData realized) (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  KernelNormalizedOverlapData.kernel_diag_ne_zero
    (ClosureAdmissibleKernelStateData.toKernelNormalizedOverlapData D) z

end ClosureAdmissibleKernelStateData

/-- Regularity forced by a realized exact closure branch.

This dependent package is the Lean-facing form of the manuscript claim that
regularity is not imported separately.  A realized closure branch supplies the
kernel-normalized overlap, the exact coincidence criterion, and the logarithmic
Hermitian geometry used downstream. -/
structure ClosureForcedRegularityData
    {P : ReproductionProblem.{u}} (realized : RealizedExactClosureData P) where
  overlap : KernelNormalizedOverlapData P
  exact_coincidence :
    ∀ z w : P.Point, overlap.normalizedOverlap z w = 1 -> z = w
  geometry : ReproductionGeometry P

namespace ClosureForcedRegularityData

variable {P : ReproductionProblem.{u}} {realized : RealizedExactClosureData P}

/-- The exact normalized coincidence package forced by the realized branch. -/
noncomputable def exactCoincidence
    (D : ClosureForcedRegularityData realized) :
    ExactNormalizedCoincidenceData P :=
  ExactNormalizedCoincidenceData.ofKernelNormalizedOverlap
    D.overlap D.exact_coincidence

/-- Closure-forced regularity makes the kernel diagonal nonzero. -/
theorem kernel_diag_ne_zero
    (D : ClosureForcedRegularityData realized) (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  KernelNormalizedOverlapData.kernel_diag_ne_zero D.overlap z

/-- The closure-forced normalized overlap has diagonal value one. -/
@[simp]
theorem normalizedOverlap_diag_eq_one
    (D : ClosureForcedRegularityData realized) (z : P.Point) :
    D.overlap.normalizedOverlap z z = 1 :=
  D.overlap.normalizedOverlap_diag_eq_one z

/-- Closure-forced exact coincidence is precisely diagonal coincidence. -/
theorem normalized_coincidence_iff_diagonal
    (D : ClosureForcedRegularityData realized) (z w : P.Point) :
    D.overlap.normalizedOverlap z w = 1 ↔ z = w :=
  D.exactCoincidence.normalized_coincidence_iff_diagonal z w

/-- Closure-forced regularity supplies the logarithmic kernel potential. -/
theorem potential_eq_log_kernel_diagonal
    (D : ClosureForcedRegularityData realized) (z : P.Point) :
    D.geometry.potential z = Real.log (Complex.re (P.Kernel z z)) :=
  D.geometry.potential_eq_log_kernel_diagonal z

/-- The underlying realized branch still preserves the maintained kernel
component of exact closure. -/
theorem closure_kernel_component_eq
    (_D : ClosureForcedRegularityData realized) :
    P.Closure P.Kernel = P.Kernel :=
  RealizedExactClosureData.closure_kernel_component_eq realized

end ClosureForcedRegularityData

namespace ClosureAdmissibleKernelStateData

variable {P : ReproductionProblem.{u}} {realized : RealizedExactClosureData P}

/-- Closure-admissible kernel states give the closure-forced regularity package. -/
noncomputable def toClosureForcedRegularityData
    (D : ClosureAdmissibleKernelStateData realized) :
    ClosureForcedRegularityData realized where
  overlap := D.toKernelNormalizedOverlapData
  exact_coincidence := D.exact_coincidence
  geometry := D.geometry

end ClosureAdmissibleKernelStateData

/-- The theorem-level assertion that every realized exact closure branch forces
the regular overlap and geometry package. -/
def ClosureForcesRegularity (P : ReproductionProblem.{u}) : Prop :=
  ∀ realized : RealizedExactClosureData P,
    Nonempty (ClosureForcedRegularityData realized)

/-- Concrete source theorem form: every realized closure branch has
closure-admissible kernel states.  This is the Lean analogue of the manuscript's
closure-admissibility lemma. -/
def ClosureForcesAdmissibleKernelStates (P : ReproductionProblem.{u}) : Prop :=
  ∀ realized : RealizedExactClosureData P,
    Nonempty (ClosureAdmissibleKernelStateData realized)

namespace ClosureForcesAdmissibleKernelStates

variable {P : ReproductionProblem.{u}}

/-- Extract closure-admissible kernel-state data from the theorem source. -/
noncomputable def data (h : ClosureForcesAdmissibleKernelStates P)
    (realized : RealizedExactClosureData P) :
    ClosureAdmissibleKernelStateData realized :=
  Classical.choice (h realized)

/-- Closure-admissible kernel states imply the regularity theorem package. -/
theorem toClosureForcesRegularity
    (h : ClosureForcesAdmissibleKernelStates P) :
    ClosureForcesRegularity P := by
  intro realized
  exact
    ⟨ClosureAdmissibleKernelStateData.toClosureForcedRegularityData
      (ClosureForcesAdmissibleKernelStates.data h realized)⟩

/-- The concrete source theorem gives nonzero diagonal kernel values. -/
theorem kernel_diag_ne_zero (h : ClosureForcesAdmissibleKernelStates P)
    (realized : RealizedExactClosureData P) (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  ClosureAdmissibleKernelStateData.kernel_diag_ne_zero
    (ClosureForcesAdmissibleKernelStates.data h realized) z

end ClosureForcesAdmissibleKernelStates

namespace ClosureForcesRegularity

variable {P : ReproductionProblem.{u}}

/-- Extract regularity data from a concrete realized closure branch. -/
noncomputable def data (h : ClosureForcesRegularity P)
    (realized : RealizedExactClosureData P) :
    ClosureForcedRegularityData realized :=
  Classical.choice (h realized)

/-- A closure-forces-regularity theorem makes the kernel diagonal nonzero on
every realized branch. -/
theorem kernel_diag_ne_zero (h : ClosureForcesRegularity P)
    (realized : RealizedExactClosureData P)
    (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  ClosureForcedRegularityData.kernel_diag_ne_zero
    (ClosureForcesRegularity.data h realized) z

/-- A closure-forces-regularity theorem supplies exact normalized coincidence on
every realized branch. -/
theorem normalized_coincidence_iff_diagonal
    (h : ClosureForcesRegularity P)
    (realized : RealizedExactClosureData P) (z w : P.Point) :
    (ClosureForcesRegularity.data h realized).overlap.normalizedOverlap z w = 1 ↔ z = w :=
  ClosureForcedRegularityData.normalized_coincidence_iff_diagonal
    (ClosureForcesRegularity.data h realized) z w

/-- A closure-forces-regularity theorem supplies the logarithmic potential on
every realized branch. -/
theorem potential_eq_log_kernel_diagonal
    (h : ClosureForcesRegularity P)
    (realized : RealizedExactClosureData P) (z : P.Point) :
    (ClosureForcesRegularity.data h realized).geometry.potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  ClosureForcedRegularityData.potential_eq_log_kernel_diagonal
    (ClosureForcesRegularity.data h realized) z

end ClosureForcesRegularity

end NoFreeParameters
end Drk
