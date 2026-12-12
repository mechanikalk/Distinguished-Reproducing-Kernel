import Drk.Papers.NoFreeParameters.BackwardReturnSelection
import Drk.Papers.NoFreeParameters.CentralBracketObstruction

/-!
Trace balance is a consequence of the nontrivial exact return of the FULL
intrinsic generator Q = A + trace(A) I, where A is one displacement pair block.
The scalar trace contribution is retained throughout the dimension argument.
Only after that argument selects dimension two is its vanishing proved.

The local-kernel endpoint still concerns the specified common two-term actual
return formula. It neither assumes that formula follows from an unspecified
DRK operation nor introduces trace balance as a datum requirement.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.IntrinsicTraceBalance

open KernelJetCarrier KernelJetGenerator BackwardReturnSelection
open Filter Topology

private theorem cayleyHamilton_two (q : Matrix (Fin 2) (Fin 2) ℂ) :
    q * q + q.det • 1 = q.trace • q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.det_fin_two,
      Fin.sum_univ_succ] <;> ring

private theorem trace_zero_of_quadratic_two (u v : Fin 2 → ℂ) (c : ℂ)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) :
    (CommutatorSelection.tangentGenerator u v).trace = 0 := by
  let q := CommutatorSelection.tangentGenerator u v
  change q.trace = 0
  change q * q = c • 1 at hquad
  by_contra ht
  have hch := cayleyHamilton_two q
  rw [hquad, ← add_smul] at hch
  have hs := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => q.trace⁻¹ • M) hch
  dsimp only at hs
  rw [smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at hs
  have hscalar : q = ((c + q.det) / q.trace) • 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using hs.symm
  have hz := CentralBracketObstruction.tangentGenerator_scalar_zero_two u v
    ((c + q.det) / q.trace) hscalar
  have hq : q = 0 := by simpa only [hz, zero_smul] using hscalar
  exact ht (by simp only [hq, Matrix.trace_zero])

/-- The full single-pair tangent generator has trace zero as a RESULT of
its nonzero scalar quadratic. Its trace term is not dropped beforehand. -/
-- Review role: BRIDGE | IntrinsicTraceBalance.trace_zero_of_quadratic
theorem trace_zero_of_quadratic {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) :
    (CommutatorSelection.tangentGenerator u v).trace = 0 := by
  have hdim := QuadraticCommutatorSelection.dimension_two u v c hc hquad
  have hm : m = 0 := by omega
  subst m
  exact trace_zero_of_quadratic_two u v c hquad

/-- The intrinsic trace relation then forces the pair block's trace to vanish. -/
-- Review role: BRIDGE | IntrinsicTraceBalance.pair_trace_zero_of_quadratic
theorem pair_trace_zero_of_quadratic {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) :
    (CommutatorSelection.pairBlock u v).trace = 0 := by
  have ht := trace_zero_of_quadratic u v c hc hquad
  rw [CommutatorSelection.tangent_trace] at ht
  have hn : ((Fintype.card (Fin (m + 2)) : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card (Fin (m + 2)))
  exact (mul_eq_zero.mp ht).resolve_left hn

/-- Q equals its pair block only AFTER the nonzero quadratic has forced
trace balance of the full intrinsic generator. -/
-- Review role: BRIDGE | IntrinsicTraceBalance.generator_eq_pairBlock_of_quadratic
theorem generator_eq_pairBlock_of_quadratic {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) :
    CommutatorSelection.tangentGenerator u v = CommutatorSelection.pairBlock u v :=
  CommutatorSelection.balanced_generator_eq_pairBlock u v
    (trace_zero_of_quadratic u v c hc hquad)

/-- A nontrivial exact common two-term return supplies both trace balances;
neither the quadratic nor trace zero is independently supplied. -/
-- Review role: BRIDGE | IntrinsicTraceBalance.trace_balance_of_twoTerm_unitary
theorem trace_balance_of_twoTerm_unitary {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : (twoTerm (CommutatorSelection.tangentGenerator u v) a b).conjTranspose *
      twoTerm (CommutatorSelection.tangentGenerator u v) a b = 1) :
    (CommutatorSelection.tangentGenerator u v).trace = 0 ∧
      (CommutatorSelection.pairBlock u v).trace = 0 ∧
      CommutatorSelection.tangentGenerator u v = CommutatorSelection.pairBlock u v := by
  have hskew := tangentGenerator_skew u v
  have hquad := quadratic_of_twoTerm_unitary _ hskew hb hreturn
  have hc := coefficient_ne_zero _ hskew hne hquad
  exact ⟨trace_zero_of_quadratic u v _ hc hquad,
    pair_trace_zero_of_quadratic u v _ hc hquad,
    generator_eq_pairBlock_of_quadratic u v _ hc hquad⟩

/-- Literal local canonical-kernel return of the specified nontrivial
two-term action forces the full generator's trace balance. -/
-- Review role: ALTERNATIVE | IntrinsicTraceBalance.trace_balance_of_local_kernel_return
theorem trace_balance_of_local_kernel_return (compact : Bool) {m : ℕ}
    (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) =
          kernel compact (m + 3) z w) :
    (CommutatorSelection.tangentGenerator u v).trace = 0 ∧
      (CommutatorSelection.pairBlock u v).trace = 0 ∧
      CommutatorSelection.tangentGenerator u v = CommutatorSelection.pairBlock u v :=
  trace_balance_of_twoTerm_unitary u v hne hb
    (KernelReturnRigidity.unitary_of_local_kernel_return compact (m + 3) (by omega) _ hreturn)

private theorem determinant_twoTerm_two (q : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) :
    (twoTerm q a b).det =
      (a : ℂ) ^ 2 + (a : ℂ) * (b : ℂ) * q.trace + (b : ℂ) ^ 2 * q.det := by
  simp [twoTerm, Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  ring

/-- The determinant of this same exact return is one as a downstream result.
No identification of the maintained kernel with a determinant representative
is used: its kernel return has already supplied the matrix Gram equation. -/
-- Review role: BRIDGE | IntrinsicTraceBalance.determinant_one_of_twoTerm_unitary
theorem determinant_one_of_twoTerm_unitary {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : (twoTerm (CommutatorSelection.tangentGenerator u v) a b).conjTranspose *
      twoTerm (CommutatorSelection.tangentGenerator u v) a b = 1) :
    (twoTerm (CommutatorSelection.tangentGenerator u v) a b).det = 1 := by
  have hdim := dimension_two_of_twoTerm_unitary u v hne hb hreturn
  have hm : m = 0 := by omega
  subst m
  let q := CommutatorSelection.tangentGenerator u v
  have ht : q.trace = 0 := (trace_balance_of_twoTerm_unitary u v hne hb hreturn).1
  have hquad := quadratic_of_twoTerm_unitary q (tangentGenerator_skew u v) hb hreturn
  have hch := cayleyHamilton_two q
  rw [hquad, ht, zero_smul, ← add_smul] at hch
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hch
  have hsum : (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) + q.det = 0 := by
    simpa using he
  have hd : q.det = -(((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) :=
    eq_neg_of_add_eq_zero_right hsum
  change (twoTerm q a b).det = 1
  rw [determinant_twoTerm_two, ht, hd]
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  ring

/-- Exact local kernel return gives determinant one for the same specified
full-generator return, after deriving its quadratic and trace balance. -/
-- Review role: ALTERNATIVE | IntrinsicTraceBalance.determinant_one_of_local_kernel_return
theorem determinant_one_of_local_kernel_return (compact : Bool) {m : ℕ}
    (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) =
          kernel compact (m + 3) z w) :
    (twoTerm (CommutatorSelection.tangentGenerator u v) a b).det = 1 :=
  determinant_one_of_twoTerm_unitary u v hne hb
    (KernelReturnRigidity.unitary_of_local_kernel_return compact (m + 3) (by omega) _ hreturn)

end Drk.FPL.IntrinsicTraceBalance
