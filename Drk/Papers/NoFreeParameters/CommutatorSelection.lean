import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Paper extract: the calculated pair block, trace-corrected tangent generator,
trace balance, and its two-vector range bound. The retained definitions and
proofs are unchanged. Alternative represented-return and determinant-flow
selection routes are omitted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CommutatorSelection

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The upper block of the commutator of two off-diagonal tangent generators. -/
-- Review role: SUPPORT | CommutatorSelection.pairBlock
def pairBlock (u v : n → ℂ) : Matrix n n ℂ :=
  fun i j => u i * star (v j) - v i * star (u j)

/-- The corresponding stabilizer action on the tangent carrier. -/
-- Review role: SUPPORT | CommutatorSelection.tangentGenerator
def tangentGenerator (u v : n → ℂ) : Matrix n n ℂ :=
  pairBlock u v + (pairBlock u v).trace • 1

omit [DecidableEq n] in
-- Review role: SUPPORT | CommutatorSelection.pairBlock_mulVec
theorem pairBlock_mulVec (u v x : n → ℂ) :
    (pairBlock u v).mulVec x =
      (∑ j, star (v j) * x j) • u - (∑ j, star (u j) * x j) • v := by
  ext i
  simp only [pairBlock, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

-- Review role: SUPPORT | CommutatorSelection.tangent_trace
theorem tangent_trace (u v : n → ℂ) :
    (tangentGenerator u v).trace =
      ((Fintype.card n : ℂ) + 1) * (pairBlock u v).trace := by
  simp only [tangentGenerator, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  ring

/-- Trace balance removes the scalar part of this calculated tangent action. -/
-- Review role: BRIDGE | CommutatorSelection.balanced_generator_eq_pairBlock
theorem balanced_generator_eq_pairBlock (u v : n → ℂ)
    (htrace : (tangentGenerator u v).trace = 0) :
    tangentGenerator u v = pairBlock u v := by
  have hn : (Fintype.card n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card n)
  have ht := (mul_eq_zero.mp ((tangent_trace u v).symm.trans htrace)).resolve_left hn
  simp [tangentGenerator, ht]

omit [DecidableEq n] in
/-- The calculated commutator image lies in its two-vector span. -/
-- Review role: SUPPORT | CommutatorSelection.pairBlock_image_mem
theorem pairBlock_image_mem (u v x : n → ℂ) :
    (pairBlock u v).mulVec x ∈ Submodule.span ℂ (Set.range ![u, v]) := by
  rw [pairBlock_mulVec]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

/-- A nonzero scalar quadratic makes the same commutator surjective;
its two-vector span therefore contains the entire carrier. -/
-- Review role: BRIDGE | CommutatorSelection.pair_span_eq_top
theorem pair_span_eq_top (u v : n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : pairBlock u v * pairBlock u v = c • 1) :
    Submodule.span ℂ (Set.range ![u, v]) = ⊤ := by
  apply top_unique
  intro x _
  have hx : (pairBlock u v).mulVec ((pairBlock u v).mulVec (c⁻¹ • x)) = x := by
    rw [Matrix.mulVec_mulVec, hquad, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul]
    simp [hc]
  rw [← hx]
  exact pairBlock_image_mem u v _

/-- A full quadratic return of one balanced tangent commutator has complex
dimension at most two. The image bound is a result, not an input. -/
-- Review role: ALTERNATIVE | CommutatorSelection.dimension_le_two
theorem dimension_le_two (u v : n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (htrace : (tangentGenerator u v).trace = 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1) :
    Fintype.card n ≤ 2 := by
  rw [balanced_generator_eq_pairBlock u v htrace] at hquad
  have hspan := pair_span_eq_top u v c hc hquad
  have hdim := finrank_range_le_card (R := ℂ) ![u, v]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range ![u, v])) ≤ 2 at hdim
  rw [hspan] at hdim
  simpa using hdim

end Drk.FPL.CommutatorSelection
