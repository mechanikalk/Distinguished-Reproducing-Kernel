import Drk.Papers.NoFreeParameters.Normalization
import Drk.Papers.NoFreeParameters.ScalarObstruction
import Drk.Upstream.Analysis.Complex.UnitBall

/-!
# No Free Parameters: Intrinsic Radial Form

This file records the first formal version of the paper's Section 6 layer.  The
analytic work is still abstract, but the statements now expose the intended
dependency: rewriting the ball kernel in intrinsic radial/contrast coordinates
is the input that produces a residual scalar obstruction.
-/

namespace Drk
namespace NoFreeParameters

open Filter
open scoped Topology
open Upstream

universe u v

variable {ι : Type v}

/-- The intrinsic radius of a point in the Euclidean complex open unit ball. -/
noncomputable def intrinsicRadius
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) : ℝ :=
  ‖(z : ComplexEuclideanSpace n)‖

theorem intrinsicRadius_nonneg
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    0 ≤ intrinsicRadius n z :=
  norm_nonneg _

theorem intrinsicRadius_lt_one
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    intrinsicRadius n z < 1 :=
  z.property

/-- A kernel on the ball is in contrast-ball form when it factors through a
single intrinsic contrast coordinate. -/
structure ContrastBallKernelForm (n : Nat) where
  kernel :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  contrast :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> ℝ
  profile : ℝ -> Complex
  kernel_eq_profile :
    ∀ z w, kernel z w = profile (contrast z w)

namespace ContrastBallKernelForm

variable {n : Nat} (F : ContrastBallKernelForm n)

@[simp]
theorem apply_eq_profile (z w : ComplexEuclideanOpenUnitBall n) :
    F.kernel z w = F.profile (F.contrast z w) :=
  F.kernel_eq_profile z w

end ContrastBallKernelForm

/-- The intrinsic radial realization of an abstract reproduction problem on a
Euclidean complex ball. -/
structure IntrinsicRadialForm (P : ReproductionProblem) where
  dimension : Nat
  identify : P.Point ≃ ComplexEuclideanOpenUnitBall dimension
  ballForm : ContrastBallKernelForm dimension
  kernel_eq_ball :
    ∀ z w, P.Kernel z w = ballForm.kernel (identify z) (identify w)

namespace IntrinsicRadialForm

variable {P : ReproductionProblem} (F : IntrinsicRadialForm P)

/-- The abstract kernel agrees with the selected ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = F.ballForm.kernel (F.identify z) (F.identify w) :=
  F.kernel_eq_ball z w

/-- Evaluate the abstract kernel through the contrast-ball profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      F.ballForm.profile (F.ballForm.contrast (F.identify z) (F.identify w)) := by
  rw [F.kernel_eq_ball]
  exact F.ballForm.kernel_eq_profile (F.identify z) (F.identify w)

end IntrinsicRadialForm

/-- Proposition 6.1: the problem kernel admits an intrinsic contrast-ball
form. -/
def ContrastBallForm (P : ReproductionProblem) : Prop :=
  Nonempty (IntrinsicRadialForm P)

namespace ContrastBallForm

variable {P : ReproductionProblem} (h : ContrastBallForm P)

/-- Extract intrinsic radial data from the contrast-ball form package. -/
noncomputable def form : IntrinsicRadialForm P :=
  Classical.choice h

/-- The dimension of the selected intrinsic ball model. -/
noncomputable def dimension : Nat :=
  h.form.dimension

/-- The selected identification of the abstract point space with the intrinsic
ball model. -/
noncomputable def identify :
    P.Point ≃ ComplexEuclideanOpenUnitBall h.dimension :=
  h.form.identify

/-- The selected contrast-ball kernel form. -/
noncomputable def ballForm : ContrastBallKernelForm h.dimension :=
  h.form.ballForm

/-- The contrast-ball package rewrites the abstract kernel through the selected
ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = h.ballForm.kernel (h.identify z) (h.identify w) :=
  h.form.kernel_eq_ball_model z w

/-- The contrast-ball form package rewrites the kernel through the selected
intrinsic contrast profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      h.ballForm.profile (h.ballForm.contrast (h.identify z) (h.identify w)) :=
  (h.form).kernel_eq_profile z w

end ContrastBallForm

/-- Proposition 6.1, at the current abstraction level: explicit intrinsic
radial data packages the contrast-ball form. -/
theorem contrast_ball_form {P : ReproductionProblem}
    (F : IntrinsicRadialForm P) : ContrastBallForm P :=
  ⟨F⟩

/-- Intrinsic radial divergence data.

The scalar asymptotic is supplied by the Section 4 scalar-obstruction layer.
The intrinsic-radius interpretation records the concrete residual closure
equality with scalar `1 + boundaryResidue`; since the residue is nonzero, this
scalar is nontrivial.
-/
structure IntrinsicRadialDivergence (P : ReproductionProblem) (l : Filter ι) where
  form : IntrinsicRadialForm P
  scalarObstruction : ScalarObstructionIntegralData P l
  residualClosure_eq :
    P.Closure P.Kernel =
      fun z w => (1 + scalarObstruction.boundaryResidue) * P.Kernel z w

namespace IntrinsicRadialDivergence

variable {P : ReproductionProblem} {l : Filter ι}
    (h : IntrinsicRadialDivergence P l)

include h

/-- Intrinsic radial divergence contains the contrast-ball form from Section 6.1. -/
theorem contrastBallForm : ContrastBallForm P :=
  contrast_ball_form h.form

/-- The residual scalar produced by the intrinsic-radius boundary residue. -/
def residualScalar : Complex :=
  1 + h.scalarObstruction.boundaryResidue

/-- The residual scalar is nontrivial because the boundary residue is nonzero. -/
theorem residualScalar_ne_one : h.residualScalar ≠ 1 :=
  one_add_ne_one_of_ne_zero h.scalarObstruction.scalar_residue_ne_zero

/-- The boundary residue driving intrinsic radial divergence is nonzero. -/
theorem boundaryResidue_ne_zero :
    h.scalarObstruction.boundaryResidue ≠ 0 :=
  h.scalarObstruction.scalar_residue_ne_zero

/-- Intrinsic radial divergence rewrites closure as multiplication by the named
residual scalar. -/
theorem residualClosure_eq_residualScalar :
    P.Closure P.Kernel =
      fun z w => h.residualScalar * P.Kernel z w :=
  h.residualClosure_eq

/-- The residual scalar closure data produced by the intrinsic-radius
interpretation of the nonzero boundary residue. -/
def residualScalarClosureData : ResidualScalarClosureData P where
  scalar := h.residualScalar
  scalar_ne_one := h.residualScalar_ne_one
  closure_eq := h.residualClosure_eq_residualScalar

/-- The residual scalar closure data stores the named residual scalar. -/
theorem residualScalarClosureData_scalar :
    h.residualScalarClosureData.scalar = h.residualScalar :=
  rfl

/-- The residual scalar closure data stores the intrinsic-radius closure
equation. -/
theorem residualScalarClosureData_closure_eq :
    h.residualScalarClosureData.closure_eq = h.residualClosure_eq_residualScalar :=
  rfl

/-- Intrinsic radial divergence produces residual scalar closure. -/
theorem residualScalarClosure : ResidualScalarClosure P :=
  h.residualScalarClosureData.toResidualScalarClosure

/-- Intrinsic radial divergence therefore produces the forbidden projective
closure obstruction. -/
theorem projectivelyClosed : ProjectivelyClosed P :=
  residual_scalar_obstruction h.residualScalarClosure

/-- Intrinsic radial divergence contradicts non-projective exactness. -/
theorem contradictsNonProjectiveExact
    (hExact : NonProjectiveExact P) : False :=
  exactness_exclusion hExact h.residualScalarClosure

/-- Intrinsic radial divergence contradicts unified exact normalization. -/
theorem contradictsUnifiedExactNormalization
    (hUnified : UnifiedExactNormalization.{u, v} P) : False :=
  hUnified.rejectsResidualScalarClosure h.residualScalarClosure

/-- Intrinsic radial divergence contradicts data-carrying unified exact
normalization. -/
theorem contradictsUnifiedExactNormalizationData
    (D : UnifiedExactNormalizationData.{u, v} P) : False :=
  D.rejectsResidualScalarClosureData h.residualScalarClosureData

/-- Intrinsic radial divergence contradicts the top-level selection hypotheses. -/
theorem contradictsSelectionHypotheses
    (hSelection : SelectionHypotheses.{u, v} P) : False :=
  hSelection.rejectsResidualScalarClosure h.residualScalarClosure

end IntrinsicRadialDivergence

/-- Corollary 6.2: scalar divergence in intrinsic radius produces residual
scalar closure. -/
theorem scalar_divergence_in_intrinsic_radius {P : ReproductionProblem}
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) :
    ResidualScalarClosure P :=
  h.residualScalarClosure

/-- The intrinsic-radius scalar divergence keeps the normalized asymptotic from
the Section 4 scalar-obstruction layer. -/
theorem intrinsic_radial_asymptotic_scalar_divergence {P : ReproductionProblem}
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) :
    Tendsto h.scalarObstruction.normalizedCoefficient l
      (𝓝 h.scalarObstruction.boundaryResidue) :=
  h.scalarObstruction.asymptotic_scalar_divergence

/-- Combining Corollary 6.2 with Theorem 7.1 gives the projective obstruction
produced by intrinsic radial divergence. -/
theorem projective_obstruction_of_intrinsic_radius_divergence
    {P : ReproductionProblem} {l : Filter ι} (h : IntrinsicRadialDivergence P l) :
    ProjectivelyClosed P :=
  h.projectivelyClosed

end NoFreeParameters
end Drk
