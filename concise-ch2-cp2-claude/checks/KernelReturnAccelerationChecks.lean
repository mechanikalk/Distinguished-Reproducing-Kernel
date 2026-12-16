import Drk.Papers.NoFreeParameters.KernelReturnAcceleration

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Drk.FPL KernelJetCarrier KernelJetGenerator KernelReturnAcceleration Filter Topology
open scoped Matrix.Norms.Operator

-- Four public results, each checked for its complete axiom profile.
#print axioms relative_velocity_skew
#print axioms relative_acceleration_selfPart
#print axioms velocity_skew
#print axioms acceleration_selfPart

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

variable {n : Type*} [Fintype n] [DecidableEq n]

-- Reparameterization is deliberately not a one-parameter group. Its actual
-- second derivative includes a skew term, which the theorem must retain.
private def curvedReturn (q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  flow q (t + t * t)

private theorem curvedReturn_derivative (q : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (curvedReturn q)
      ((1 + (t + t)) • (curvedReturn q t * q)) t := by
  have hc := (hasDerivAt_id t).add ((hasDerivAt_id t).mul (hasDerivAt_id t))
  have hf := (hasDerivAt_exp_smul_const (𝕂 := ℝ) q (t + t * t)).scomp t hc
  simpa [curvedReturn, flow] using hf

private theorem curvedReturn_deriv (q : Matrix n n ℂ) :
    deriv (curvedReturn q) = fun t => (1 + (t + t)) • (curvedReturn q t * q) :=
  deriv_eq (curvedReturn_derivative q)

private theorem curvedReturn_second (q : Matrix n n ℂ) :
    HasDerivAt (deriv (curvedReturn q)) ((2 : ℝ) • q + q * q) 0 := by
  rw [curvedReturn_deriv]
  have hc := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    ((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_id (0 : ℝ)))
  have hf := hc.smul ((curvedReturn_derivative q 0).mul_const q)
  convert hf using 1
  simp [curvedReturn, flow]
  module

-- Both canonical kernel signs and every positive exponent are exercised.
-- The resulting acceleration identity is weaker than scalarity, as required.
example (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) :
    ReturnReconstruction.selfPart ((2 : ℝ) • q + q * q) = q * q := by
  have hret : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : n → ℂ),
      ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p ((curvedReturn q t).mulVec z)
          ((curvedReturn q t).mulVec w) = kernel compact p z w :=
    Eventually.of_forall fun t => Eventually.of_forall fun z =>
      Eventually.of_forall fun w => flow_preserves_kernel compact p q hq (t + t * t) z w
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (curvedReturn q) t :=
    Eventually.of_forall fun t => (curvedReturn_derivative q t).differentiableAt
  have h := acceleration_selfPart compact p hp (curvedReturn q)
    (by simp [curvedReturn, flow]) hret hd (curvedReturn_second q).differentiableAt
  rw [(curvedReturn_second q).deriv, (curvedReturn_derivative q 0).deriv] at h
  simpa [curvedReturn, flow] using h

-- A genuine return curve with arbitrary unitary base W. Exact kernel return
-- and regularity are calculated here, instead of supplied as test hypotheses.
example (compact : Bool) (W q : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : W.conjTranspose * W = 1) (hq : q.conjTranspose = -q) :
    let U := fun t : ℝ => W * flow q t
    ReturnReconstruction.selfPart ((U 0).conjTranspose * deriv (deriv U) 0) =
      ((U 0).conjTranspose * deriv U 0) * ((U 0).conjTranspose * deriv U 0) := by
  let U := fun t : ℝ => W * flow q t
  have hd (t : ℝ) : HasDerivAt U (W * (flow q t * q)) t := by
    exact (hasDerivAt_exp_smul_const (𝕂 := ℝ) q t).const_mul W
  have he : deriv U = fun t => W * (flow q t * q) := deriv_eq hd
  have hsecond : DifferentiableAt ℝ (deriv U) 0 := by
    rw [he]
    exact (((flow_derivative q).mul_const q).const_mul W).differentiableAt
  have hret : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin 2 → ℂ),
        kernel compact 3 ((U t).mulVec z) ((U t).mulVec w) = kernel compact 3 z w := by
    apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro z
    apply Eventually.of_forall
    intro w
    simp only [U, ← Matrix.mulVec_mulVec]
    rw [KernelSectionTransport.kernel_unitary_invariant compact 3 W hW]
    exact flow_preserves_kernel compact 3 q hq t z w
  exact relative_acceleration_selfPart compact 3 (by decide) U hret
    (Eventually.of_forall fun t => (hd t).differentiableAt) hsecond
