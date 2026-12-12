import Drk.Papers.NoFreeParameters.KernelJetGenerator

/-!
Recursive regeneration of the full intrinsic generator from the transported
displacement pair. The matrix Q is always A + trace(A) I, with A formed from
the current pair. Its own geometric flow transports that pair and regenerates
exactly the same Q. Both the kernel and this generator are therefore preserved
under repeated evaluations, with an inverse step giving predecessors.

These are calculated coordinate and first-response transport identities.
They neither identify this pair update with the complete DRK whole-state
action nor infer a common two-term return from recursive exactness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.IntrinsicGeneratorRecursion

open Matrix CommutatorSelection KernelJetGenerator KernelJetCarrier
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

omit [Fintype n] [DecidableEq n] in
private theorem pairBlock_outer (u v : n → ℂ) :
    pairBlock u v = vecMulVec u (star v) - vecMulVec v (star u) := rfl

omit [DecidableEq n] in
/-- The pair block transforms by the same matrix on both displacements. -/
-- Review role: SUPPORT | IntrinsicGeneratorRecursion.pairBlock_covariance
theorem pairBlock_covariance (U : Matrix n n ℂ) (u v : n → ℂ) :
    pairBlock (U.mulVec u) (U.mulVec v) = U * pairBlock u v * U.conjTranspose := by
  simp only [pairBlock_outer, star_mulVec, mul_sub, sub_mul, mul_vecMulVec,
    vecMulVec_mul]

/-- Unitarity preserves the trace correction in the full tangent action. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.tangentGenerator_covariance
theorem tangentGenerator_covariance (U : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) (u v : n → ℂ) :
    tangentGenerator (U.mulVec u) (U.mulVec v) =
      U * tangentGenerator u v * U.conjTranspose := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have ht : (U * pairBlock u v * U.conjTranspose).trace = (pairBlock u v).trace := by
    rw [trace_mul_cycle, hU, one_mul]
  simp only [tangentGenerator, pairBlock_covariance, ht, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, hU']

/-- A commuting unitary transport regenerates the full Q from its moved pair. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.tangentGenerator_eq_of_commuting_unitary
theorem tangentGenerator_eq_of_commuting_unitary (U : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) (u v : n → ℂ)
    (hcomm : Commute U (tangentGenerator u v)) :
    tangentGenerator (U.mulVec u) (U.mulVec v) = tangentGenerator u v := by
  rw [tangentGenerator_covariance U hU, hcomm.eq, Matrix.mul_assoc,
    mul_eq_one_comm.mp hU, mul_one]

-- Review role: SUPPORT | IntrinsicGeneratorRecursion.flow_commutes_generator
theorem flow_commutes_generator (Q : Matrix n n ℂ) (t : ℝ) :
    Commute (flow Q t) Q := by
  exact ((Commute.refl Q).smul_left t).exp_left

-- Review role: SUPPORT | IntrinsicGeneratorRecursion.flow_add
theorem flow_add (Q : Matrix n n ℂ) (s t : ℝ) :
    flow Q (s + t) = flow Q s * flow Q t := by
  unfold flow
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl Q).smul_left s).smul_right t)

/-- Compute the full intrinsic generator from the current pair. -/
def pairGenerator (p : (n → ℂ) × (n → ℂ)) : Matrix n n ℂ :=
  tangentGenerator p.1 p.2

/-- Update the pair by the flow of the generator computed from that pair. -/
def pairStep (t : ℝ) (p : (n → ℂ) × (n → ℂ)) : (n → ℂ) × (n → ℂ) :=
  ((flow (pairGenerator p) t).mulVec p.1, (flow (pairGenerator p) t).mulVec p.2)

/-- Recomputing after the update gives the same full intrinsic generator. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.pairStep_generator
theorem pairStep_generator (t : ℝ) (p : (n → ℂ) × (n → ℂ)) :
    pairGenerator (pairStep t p) = pairGenerator p := by
  exact tangentGenerator_eq_of_commuting_unitary _
    (flow_unitary _ (tangentGenerator_skew p.1 p.2) t) p.1 p.2
    (flow_commutes_generator _ t)

-- Review role: SUPPORT | IntrinsicGeneratorRecursion.pairStep_zero
theorem pairStep_zero (p : (n → ℂ) × (n → ℂ)) : pairStep 0 p = p := by
  simp [pairStep, flow]

/-- Re-evaluation uses the regenerated generator, giving the flow law. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.pairStep_add
theorem pairStep_add (s t : ℝ) (p : (n → ℂ) × (n → ℂ)) :
    pairStep s (pairStep t p) = pairStep (s + t) p := by
  change ((flow (pairGenerator (pairStep t p)) s).mulVec (pairStep t p).1,
    (flow (pairGenerator (pairStep t p)) s).mulVec (pairStep t p).2) = pairStep (s + t) p
  rw [pairStep_generator]
  simp only [pairStep, Matrix.mulVec_mulVec, ← flow_add]

/-- The same construction has a predecessor step; it is not forward-only. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.pairStep_inverse
theorem pairStep_inverse (t : ℝ) (p : (n → ℂ) × (n → ℂ)) :
    pairStep (-t) (pairStep t p) = p ∧ pairStep t (pairStep (-t) p) = p := by
  simp [pairStep_add, pairStep_zero]

/-- Repeated evaluation equals the same generated flow at accumulated time. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.pairStep_iterate
theorem pairStep_iterate (t : ℝ) (p : (n → ℂ) × (n → ℂ)) (m : ℕ) :
    (pairStep t)^[m] p = pairStep ((m : ℝ) * t) p := by
  induction m with
  | zero => simp [pairStep_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pairStep_add]
    congr 1
    push_cast
    ring

-- Review role: BRIDGE | IntrinsicGeneratorRecursion.recursive_generator
theorem recursive_generator (t : ℝ) (p : (n → ℂ) × (n → ℂ)) (m : ℕ) :
    pairGenerator ((pairStep t)^[m] p) = pairGenerator p := by
  rw [pairStep_iterate, pairStep_generator]

/-- The same canonical kernel compares the updated pair exactly. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.pairStep_kernel
theorem pairStep_kernel (compact : Bool) (degree : ℕ) (t : ℝ)
    (p : (n → ℂ) × (n → ℂ)) :
    kernel compact degree (pairStep t p).1 (pairStep t p).2 =
      kernel compact degree p.1 p.2 :=
  commutator_flow_preserves_kernel compact degree p.1 p.2 p.1 p.2 t

-- Review role: BRIDGE | IntrinsicGeneratorRecursion.recursive_kernel
theorem recursive_kernel (compact : Bool) (degree : ℕ) (t : ℝ)
    (p : (n → ℂ) × (n → ℂ)) (m : ℕ) :
    kernel compact degree ((pairStep t)^[m] p).1 ((pairStep t)^[m] p).2 =
      kernel compact degree p.1 p.2 := by
  rw [pairStep_iterate]
  exact pairStep_kernel compact degree _ p

/-- At every recursive evaluation the regenerated flow preserves the complete
canonical kernel, for arbitrary arguments, not only the transported pair. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.recursive_full_kernel_return
theorem recursive_full_kernel_return (compact : Bool) (degree : ℕ) (t : ℝ)
    (p : (n → ℂ) × (n → ℂ)) (m : ℕ) (z w : n → ℂ) :
    kernel compact degree
      ((flow (pairGenerator ((pairStep t)^[m] p)) t).mulVec z)
      ((flow (pairGenerator ((pairStep t)^[m] p)) t).mulVec w) =
      kernel compact degree z w := by
  rw [recursive_generator]
  exact commutator_flow_preserves_kernel compact degree p.1 p.2 z w t

/-- The accumulated transport identified by `pairStep_iterate` preserves the
full kernel on arbitrary arguments at every iteration. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.accumulated_full_kernel_return
theorem accumulated_full_kernel_return (compact : Bool) (degree : ℕ) (t : ℝ)
    (p : (n → ℂ) × (n → ℂ)) (m : ℕ) (z w : n → ℂ) :
    kernel compact degree
      ((flow (pairGenerator p) ((m : ℝ) * t)).mulVec z)
      ((flow (pairGenerator p) ((m : ℝ) * t)).mulVec w) =
      kernel compact degree z w :=
  commutator_flow_preserves_kernel compact degree p.1 p.2 z w ((m : ℝ) * t)

end Drk.FPL.IntrinsicGeneratorRecursion
