import Drk.Papers.NoFreeParameters.TraceReturn
import Drk.Papers.NoFreeParameters.DeterminantConnections
import Drk.Papers.NoFreeParameters.CH2BalancedReturn
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
A dimension bound for a calculated single tangent commutator.
The full matrix is retained. No common horizontal action, diagonal form,
boundary exhaustion, or rank bound is a premise. The two-vector image bound
is proved from the displayed commutator formula.

This is a candidate-construction theorem. Identifying the actual DRK generator
with this single commutator remains a separate obligation; a sum of unrelated
commutators need not have this image bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CommutatorSelection

open Matrix
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The upper block of the commutator of two off-diagonal tangent generators. -/
-- Review role: SUPPORT | CommutatorSelection.pairBlock
def pairBlock (u v : n → ℂ) : Matrix n n ℂ :=
  fun i j => u i * star (v j) - v i * star (u j)

/-- The corresponding stabilizer action on the tangent carrier. -/
-- Review role: SUPPORT | CommutatorSelection.tangentGenerator
def tangentGenerator (u v : n → ℂ) : Matrix n n ℂ :=
  pairBlock u v + (pairBlock u v).trace • 1

/-- Off-diagonal tangent matrix in any complex dimension. -/
-- Review role: SUPPORT | CommutatorSelection.displacement
def displacement (u : n → ℂ) : Matrix (Option n) (Option n) ℂ
  | some i, none => u i
  | none, some j => star (u j)
  | _, _ => 0

/-- The corresponding traceless stabilizer matrix. -/
-- Review role: SUPPORT | CommutatorSelection.stabilizer
def stabilizer (A : Matrix n n ℂ) : Matrix (Option n) (Option n) ℂ
  | some i, some j => A i j
  | none, none => -A.trace
  | _, _ => 0

/-- Calculate the bracket before imposing a dimension or trace restriction. -/
-- Review role: SUPPORT | CommutatorSelection.displacement_commutator
theorem displacement_commutator (u v : n → ℂ) :
    ⁅displacement u, displacement v⁆ = stabilizer (pairBlock u v) := by
  ext i j
  cases i <;> cases j <;>
    simp [Ring.lie_def, displacement, stabilizer, pairBlock, Matrix.mul_apply,
      Fintype.sum_option, Matrix.trace, Matrix.diag, Finset.sum_sub_distrib,
      mul_comm]

/-- The induced tangent action includes the distinguished-line contribution. -/
-- Review role: SUPPORT | CommutatorSelection.stabilizer_tangent_action
theorem stabilizer_tangent_action (A : Matrix n n ℂ) (x : n → ℂ) (i : n) :
    ⁅stabilizer A, displacement x⁆ (some i) none =
      (A + A.trace • (1 : Matrix n n ℂ)).mulVec x i := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Ring.lie_def, displacement, stabilizer, Matrix.mul_apply, Fintype.sum_option,
    Matrix.mulVec, dotProduct, mul_comm]

/-- One pair of tangent displacements gives the same full tangent generator. -/
-- Review role: BRIDGE | CommutatorSelection.double_commutator_tangent
theorem double_commutator_tangent (u v x : n → ℂ) (i : n) :
    ⁅⁅displacement u, displacement v⁆, displacement x⁆ (some i) none =
      (tangentGenerator u v).mulVec x i := by
  rw [displacement_commutator, stabilizer_tangent_action]
  rfl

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

/-- Among complex candidates of dimension at least two, the same concrete
commutator and quadratic select dimension two without horizontal covariance. -/
-- Review role: ALTERNATIVE | CommutatorSelection.dimension_two
theorem dimension_two {m : ℕ} (u v : Fin (m + 2) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (htrace : (tangentGenerator u v).trace = 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1) : m + 2 = 2 := by
  have h := dimension_le_two u v c hc htrace hquad
  simp only [Fintype.card_fin] at h
  omega

/-- The trace input is supplied by the determinant identity already proved
for the same Euler return; no covariance is used. -/
-- Review role: ALTERNATIVE | CommutatorSelection.dimension_two_of_euler_determinant
theorem dimension_two_of_euler_determinant {m : ℕ}
    (u v : Fin (m + 2) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      ((Real.cos t : ℂ) • (1 : Matrix (Fin (m+2)) (Fin (m+2)) ℂ) +
        (Real.sin t : ℂ) • tangentGenerator u v).det = 1) : m + 2 = 2 :=
  dimension_two u v c hc (TraceReturn.trace_zero_of_euler_determinant _ hdet) hquad

/-- The previously calculated balanced CH2 matrix is one such commutator.
This proves compatibility of the new construction with that candidate. -/
-- Review role: BRIDGE | CommutatorSelection.balanced_ch2_is_single_commutator
theorem balanced_ch2_is_single_commutator :
    tangentGenerator ![1, 1] ![-Complex.I / 2, Complex.I / 2] =
      CH2BalancedReturn.balancedGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tangentGenerator, pairBlock, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, CH2BalancedReturn.balancedGenerator] <;> ring

section ActualReturn
local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

/-- Connect the calculated commutator directly to the SAME actual return.
The datum supplies determinant one, the derivative supplies trace zero, and
the computed bracket supplies the image bound. No separate determinant,
trace, covariance, C7, or rank condition is requested. The actual output
formula and identification of its derivative as this commutator remain
construction inputs, as does the established nonzero quadratic. -/
-- Review role: ALTERNATIVE | CommutatorSelection.dimension_two_of_actual_return
theorem dimension_two_of_actual_return
    {Kernel State : Type*} [AddCommGroup Kernel] [Module ℂ Kernel]
    (P : Drk.DRK.ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {m : ℕ}
    (u v : Fin (m + 2) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1)
    (γ : ℝ → State) (hadm : ∀ᶠ t in 𝓝 (0 : ℝ), D.admitted (γ t))
    (U : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U (tangentGenerator u v) 0)
    (houtput : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ next, P.action (γ t) = some ((U t).det • P.kernel, next)) : m + 2 = 2 := by
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (U t).det = 1 := by
    filter_upwards [hadm, houtput] with t ht hout
    obtain ⟨next, hnext⟩ := hout
    exact DeterminantConnections.determinant_one_of_admitted_output P D B (U t) ht hnext
  exact dimension_two u v c hc
    (TraceReturn.trace_zero_of_determinant_one U _ hzero hderiv hdet) hquad

end ActualReturn

section ExistingScalarReturn
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal

/-- Supply the nonzero quadratic from the EXISTING scalar conclusions, in
the same represented generated algebra. The commutator identity and trace
balance are still verified construction data; no fresh quadratic or frequency
is requested by this dimension theorem. -/
-- Review role: ALTERNATIVE | CommutatorSelection.dimension_two_of_existing_scalar_return
theorem dimension_two_of_existing_scalar_return
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+2)) (Fin (m+2)) ℂ)
    (u v : Fin (m+2) → ℂ)
    (hcomm : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ = tangentGenerator u v)
    (htrace : (tangentGenerator u v).trace = 0) : m + 2 = 2 := by
  obtain ⟨ω, hω, hquad, _⟩ := h.2.2
  let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hsub : q * q = (-(ω ^ 2)) • 1 := by
    apply Subtype.ext
    change Q * Q = Complex.ofReal (-(ω ^ 2)) • 1
    simpa only [Complex.ofReal_neg] using hquad
  have hm := congrArg ρ hsub
  simp only [map_mul, map_smul, map_one] at hm
  change (ρ q) * (ρ q) = ((-(ω ^ 2) : ℝ) : ℂ) • 1 at hm
  change ρ q = tangentGenerator u v at hcomm
  rw [hcomm] at hm
  have hc : ((-(ω ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 hω.ne')
  exact dimension_two u v _ hc htrace hm

end ExistingScalarReturn

end Drk.FPL.CommutatorSelection
