import Drk.Papers.NoFreeParameters.Normalization
import Drk.Papers.NoFreeParameters.ScalarObstruction
import Drk.Papers.BoundaryScalarObstruction.PowerLaw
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

/-- A complex-valued contrast-ball form.

The paper's closed-form Bergman kernel is naturally a function of the Hermitian
contrast `⟪z,w⟫`, not only of a real radial coordinate.  This structure records
that off-diagonal form while leaving the older real-valued `ContrastBallKernelForm`
available for purely radial/diagonal arguments. -/
structure ComplexContrastBallKernelForm (n : Nat) where
  kernel :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  contrast :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  profile : Complex -> Complex
  kernel_eq_profile :
    ∀ z w, kernel z w = profile (contrast z w)

namespace ComplexContrastBallKernelForm

variable {n : Nat} (F : ComplexContrastBallKernelForm n)

@[simp]
theorem apply_eq_profile (z w : ComplexEuclideanOpenUnitBall n) :
    F.kernel z w = F.profile (F.contrast z w) :=
  F.kernel_eq_profile z w

end ComplexContrastBallKernelForm

/-- The closed-form Euclidean Bergman power-law kernel as a complex
Hermitian-contrast ball form. -/
noncomputable def euclideanBergmanPowerLawComplexContrastBallForm
    (n exponent : Nat) : ComplexContrastBallKernelForm n where
  kernel :=
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
      n exponent
  contrast := BoundaryScalarObstruction.complexEuclideanBallHermitian n
  profile := fun ζ => ((1 : Complex) - ζ) ^ (-(exponent : Int))
  kernel_eq_profile := by
    intro z w
    rfl

namespace euclideanBergmanPowerLawComplexContrastBallForm

@[simp]
theorem kernel_eq
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    (euclideanBergmanPowerLawComplexContrastBallForm n exponent).kernel z w =
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        n exponent z w :=
  rfl

@[simp]
theorem contrast_eq
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    (euclideanBergmanPowerLawComplexContrastBallForm n exponent).contrast z w =
      BoundaryScalarObstruction.complexEuclideanBallHermitian n z w :=
  rfl

theorem kernel_eq_profile
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        n exponent z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian n z w) ^
        (-(exponent : Int)) :=
  rfl

end euclideanBergmanPowerLawComplexContrastBallForm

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

/-- The complex Hermitian-contrast realization of an abstract reproduction
problem on a Euclidean complex ball. -/
structure ComplexIntrinsicRadialForm (P : ReproductionProblem) where
  dimension : Nat
  identify : P.Point ≃ ComplexEuclideanOpenUnitBall dimension
  ballForm : ComplexContrastBallKernelForm dimension
  kernel_eq_ball :
    ∀ z w, P.Kernel z w = ballForm.kernel (identify z) (identify w)

namespace ComplexIntrinsicRadialForm

variable {P : ReproductionProblem} (F : ComplexIntrinsicRadialForm P)

/-- The abstract kernel agrees with the selected complex-contrast ball-kernel
model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = F.ballForm.kernel (F.identify z) (F.identify w) :=
  F.kernel_eq_ball z w

/-- Evaluate the abstract kernel through the selected complex contrast
profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      F.ballForm.profile (F.ballForm.contrast (F.identify z) (F.identify w)) := by
  rw [F.kernel_eq_ball]
  exact F.ballForm.kernel_eq_profile (F.identify z) (F.identify w)

end ComplexIntrinsicRadialForm

/-- Proposition 6.1: the problem kernel admits an intrinsic contrast-ball
form. -/
def ContrastBallForm (P : ReproductionProblem) : Prop :=
  Nonempty (IntrinsicRadialForm P)

/-- Proposition 6.1 in the off-diagonal closed-form setting: the problem kernel
admits a complex Hermitian-contrast ball form. -/
def ComplexContrastBallForm (P : ReproductionProblem) : Prop :=
  Nonempty (ComplexIntrinsicRadialForm P)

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

namespace ComplexContrastBallForm

variable {P : ReproductionProblem} (h : ComplexContrastBallForm P)

/-- Extract complex intrinsic radial data from the contrast-ball form package. -/
noncomputable def form : ComplexIntrinsicRadialForm P :=
  Classical.choice h

/-- The dimension of the selected complex-contrast ball model. -/
noncomputable def dimension : Nat :=
  h.form.dimension

/-- The selected identification of the abstract point space with the Euclidean
ball model. -/
noncomputable def identify :
    P.Point ≃ ComplexEuclideanOpenUnitBall h.dimension :=
  h.form.identify

/-- The selected complex-contrast ball kernel form. -/
noncomputable def ballForm : ComplexContrastBallKernelForm h.dimension :=
  h.form.ballForm

/-- The complex-contrast package rewrites the abstract kernel through the
selected ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = h.ballForm.kernel (h.identify z) (h.identify w) :=
  h.form.kernel_eq_ball_model z w

/-- The complex-contrast package rewrites the kernel through its selected
profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      h.ballForm.profile (h.ballForm.contrast (h.identify z) (h.identify w)) :=
  h.form.kernel_eq_profile z w

end ComplexContrastBallForm

/-- Proposition 6.1, complex Hermitian-contrast version: explicit complex
intrinsic radial data packages the contrast-ball form. -/
theorem complex_contrast_ball_form {P : ReproductionProblem}
    (F : ComplexIntrinsicRadialForm P) : ComplexContrastBallForm P :=
  ⟨F⟩

/-- Closed-form Euclidean Bergman power-law data supplies the off-diagonal
complex Hermitian-contrast form used by Section 6. -/
noncomputable def complexIntrinsicRadialForm_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    ComplexIntrinsicRadialForm P where
  dimension := D.dimension
  identify := D.identify
  ballForm :=
    euclideanBergmanPowerLawComplexContrastBallForm D.dimension D.exponent
  kernel_eq_ball := by
    intro z w
    rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]
    rfl

/-- Closed-form Euclidean Bergman power-law data gives the Section 6
complex-contrast ball form directly. -/
theorem complex_contrast_ball_form_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    ComplexContrastBallForm P :=
  complex_contrast_ball_form
    (complexIntrinsicRadialForm_of_closedFormEuclideanBall D)

/-- The closed-form Euclidean route rewrites the reproduction kernel through
the Hermitian contrast profile. -/
theorem closedFormEuclideanBall_kernel_eq_complexContrastProfile
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify w)) ^
        (-(D.exponent : Int)) := by
  rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]
  rfl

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
