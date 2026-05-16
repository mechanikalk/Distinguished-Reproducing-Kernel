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
structure EulerCancellationData (P : ReproductionProblem) where
  overlap : PhaseContrastOverlapData P
  realizedBranch : P.Point -> P.Point -> Prop
  eulerDefect : P.Point -> P.Point -> Complex
  eulerDefect_eq_overlap_sub_phaseContrast :
    ∀ z w : P.Point, realizedBranch z w ->
      eulerDefect z w =
        overlap.normalizedOverlap z w -
          overlap.phase z w * overlap.contrastProfile (overlap.contrast z w)

namespace EulerCancellationData

variable {P : ReproductionProblem} (D : EulerCancellationData P)

/-- The Euler defect vanishes on the realized branch. -/
def VanishesOnRealizedBranch : Prop :=
  ∀ z w : P.Point, D.realizedBranch z w -> D.eulerDefect z w = 0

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
theorem euler_cancellation_on_realized_branch
    (hHol : D.overlap.Holomorphic) :
    D.VanishesOnRealizedBranch := by
  intro z w hBranch
  have hCompat :=
    D.overlap.holomorphicity_phase_contrast_compatibility hHol
  rw [D.eulerDefect_eq_overlap_sub_phaseContrast z w hBranch,
    hCompat z w, sub_self]

/-- The stored holomorphy proof gives the paper-facing cancellation theorem. -/
theorem euler_cancellation :
    D.VanishesOnRealizedBranch :=
  D.euler_cancellation_on_realized_branch D.overlap.holomorphic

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

end EulerCancellationData

end NoFreeParameters
end Drk
