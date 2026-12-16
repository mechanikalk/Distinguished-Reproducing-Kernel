import Drk.Papers.NoFreeParameters.ReturnReconstruction
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
Differentiate the actual represented return curve twice. Exact return of the
same canonical kernel first supplies its Gram identity. Its first derivative
is skew-Hermitian, and the Hermitian part of its second derivative is the
square of its first derivative when the base return is the identity.

The relative statements use the inverse of the actual base return, whose
unitarity is itself obtained from exact kernel return. They neither change the
kernel nor add an independently supplied generator. Differentiability is a
regularity condition on this represented curve, not a new datum clause.

These identities do not say that the square is scalar, identify a single
commutator, or prove dimension selection.

These are conditional statements about a represented carrier curve; this
module does not construct that curve from ClosureProposal.successor or
identify its relative velocity with tangentGenerator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelReturnAcceleration

open KernelJetCarrier Filter Topology
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

private theorem gram_derivative_zero (U : ℝ → Matrix n n ℂ) (t : ℝ)
    (hunitary : ∀ᶠ s in 𝓝 t, (U s).conjTranspose * U s = 1)
    (hdiff : DifferentiableAt ℝ U t) :
    (deriv U t).conjTranspose * U t + (U t).conjTranspose * deriv U t = 0 := by
  have hd := hdiff.hasDerivAt.star.mul hdiff.hasDerivAt
  have he : (fun s => star (U s) * U s) =ᶠ[𝓝 t]
      (fun _ => (1 : Matrix n n ℂ)) := hunitary
  exact hd.unique ((hasDerivAt_const t (1 : Matrix n n ℂ)).congr_of_eventuallyEq he)

private theorem gram_second_derivative_zero (U : ℝ → Matrix n n ℂ)
    (hunitary : ∀ᶠ t in 𝓝 (0 : ℝ), (U t).conjTranspose * U t = 1)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ U t)
    (hsecond : DifferentiableAt ℝ (deriv U) 0) :
    (deriv (deriv U) 0).conjTranspose * U 0 +
        (deriv U 0).conjTranspose * deriv U 0 +
      ((deriv U 0).conjTranspose * deriv U 0 +
        (U 0).conjTranspose * deriv (deriv U) 0) = 0 := by
  have hfirst := hdiff.self_of_nhds.hasDerivAt
  have he : (fun t => (deriv U t).conjTranspose * U t +
      (U t).conjTranspose * deriv U t) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hunitary.eventually_nhds, hdiff] with t ht hd
    exact gram_derivative_zero U t ht hd
  have hd := (hsecond.hasDerivAt.star.mul hfirst).add
    (hfirst.star.mul hsecond.hasDerivAt)
  exact hd.unique ((hasDerivAt_const 0 (0 : Matrix n n ℂ)).congr_of_eventuallyEq he)

private theorem eventually_unitary_of_kernel_return (compact : Bool) (p : ℕ)
    (hp : p ≠ 0) (U : ℝ → Matrix n n ℂ)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : n → ℂ),
      ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p ((U t).mulVec z) ((U t).mulVec w) = kernel compact p z w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (U t).conjTranspose * U t = 1 := by
  filter_upwards [hreturn] with t ht
  exact KernelReturnRigidity.unitary_of_local_kernel_return compact p hp (U t) ht

/-- The velocity relative to the actual base return is skew-Hermitian. The
inverse base return is prescribed by the kernel Gram identity. -/
-- Review role: BRIDGE | KernelReturnAcceleration.relative_velocity_skew
theorem relative_velocity_skew (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : ℝ → Matrix n n ℂ)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : n → ℂ),
      ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p ((U t).mulVec z) ((U t).mulVec w) = kernel compact p z w)
    (hdiff : DifferentiableAt ℝ U 0) :
    ((U 0).conjTranspose * deriv U 0).conjTranspose =
      -((U 0).conjTranspose * deriv U 0) := by
  have hu := eventually_unitary_of_kernel_return compact p hp U hreturn
  have hg := gram_derivative_zero U 0 hu hdiff
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left hg

/-- The actual second derivative has a Hermitian part fixed by the square of
the actual first derivative, both expressed relative to the base return.
No scalarity of that square is assumed or concluded. -/
-- Review role: BRIDGE | KernelReturnAcceleration.relative_acceleration_selfPart
theorem relative_acceleration_selfPart (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : ℝ → Matrix n n ℂ)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : n → ℂ),
      ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p ((U t).mulVec z) ((U t).mulVec w) = kernel compact p z w)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ U t)
    (hsecond : DifferentiableAt ℝ (deriv U) 0) :
    ReturnReconstruction.selfPart ((U 0).conjTranspose * deriv (deriv U) 0) =
      ((U 0).conjTranspose * deriv U 0) * ((U 0).conjTranspose * deriv U 0) := by
  have hu := eventually_unitary_of_kernel_return compact p hp U hreturn
  have hu₀ := hu.self_of_nhds
  have hu₀' : U 0 * (U 0).conjTranspose = 1 := mul_eq_one_comm.mp hu₀
  have hskew := relative_velocity_skew compact p hp U hreturn hdiff.self_of_nhds
  have hg := gram_second_derivative_zero U hu hdiff hsecond
  have hprod :
      ((U 0).conjTranspose * deriv U 0) * ((U 0).conjTranspose * deriv U 0) =
        -((deriv U 0).conjTranspose * deriv U 0) := by
    calc
      _ = -(((U 0).conjTranspose * deriv U 0).conjTranspose *
          ((U 0).conjTranspose * deriv U 0)) := by rw [hskew, neg_mul, neg_neg]
      _ = _ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [← mul_assoc, mul_assoc (deriv U 0).conjTranspose, hu₀', mul_one]
  rw [hprod]
  simp only [ReturnReconstruction.selfPart, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hs : (U 0).conjTranspose * deriv (deriv U) 0 +
      (deriv (deriv U) 0).conjTranspose * U 0 =
        -(2 : ℂ) • ((deriv U 0).conjTranspose * deriv U 0) := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℂ => M i j) hg
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hij
  rw [hs, smul_smul]
  norm_num

/-- At an identity base return, the first derivative itself is skew-Hermitian. -/
-- Review role: BRIDGE | KernelReturnAcceleration.velocity_skew
theorem velocity_skew (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : ℝ → Matrix n n ℂ) (hzero : U 0 = 1)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : n → ℂ),
      ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p ((U t).mulVec z) ((U t).mulVec w) = kernel compact p z w)
    (hdiff : DifferentiableAt ℝ U 0) :
    (deriv U 0).conjTranspose = -(deriv U 0) := by
  simpa only [hzero, Matrix.conjTranspose_one, one_mul] using
    relative_velocity_skew compact p hp U hreturn hdiff

/-- Identity-base form of the acceleration identity. Both derivatives are
computed from U; neither is an independent response supplied to the theorem. -/
-- Review role: BRIDGE | KernelReturnAcceleration.acceleration_selfPart
theorem acceleration_selfPart (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : ℝ → Matrix n n ℂ) (hzero : U 0 = 1)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : n → ℂ),
      ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p ((U t).mulVec z) ((U t).mulVec w) = kernel compact p z w)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ U t)
    (hsecond : DifferentiableAt ℝ (deriv U) 0) :
    ReturnReconstruction.selfPart (deriv (deriv U) 0) = deriv U 0 * deriv U 0 := by
  simpa only [hzero, Matrix.conjTranspose_one, one_mul] using
    relative_acceleration_selfPart compact p hp U hreturn hdiff hsecond

end Drk.FPL.KernelReturnAcceleration
