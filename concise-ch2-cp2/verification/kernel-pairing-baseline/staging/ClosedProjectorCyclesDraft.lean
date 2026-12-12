import Concise.GenericTraceProjectorDraft
import Concise.ClosedCycles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
CDI3195–3219: every nonempty finite closed cycle is the trace of the
actual reversed product of rank-one projectors. Operators are genuine
linear endomorphisms on an arbitrary complex carrier. No commutativity of
endomorphism multiplication, conjugation of the cycle, or desired trace
identity is assumed. The raw algebraic statement holds in every finite
dimension and even under scalar totalization; source wrappers retain their
nonnull domains. The affine wrapper additionally retains m≥2 and nonzero
adjacent pairings from the signed-cycle definition CDI2844–2865.

Only ordinary Lean semantic proofs are supplied, not native certificates or
solution members. Complex/module/finite-product foundations remain explicit.
-/

noncomputable section
namespace Concise.ClosedProjectorCyclesDraft
open ArbitraryHermitianGeometry GenericTraceProjectorDraft
open scoped BigOperators Matrix
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Literal reversed list product: P(last) ... P(first), including order. -/
def reverseProduct (B : HermitianForm V) {m : ℕ} (x : Fin m → V) : Module.End ℂ V :=
  (List.ofFn (fun i => projector B (x i))).reverse.prod

def openEdges (B : HermitianForm V) {n : ℕ} (x : Fin (n + 1) → V) : ℂ :=
  ∏ i : Fin n, B (x i.castSucc) (x i.succ)

def diagonals (B : HermitianForm V) {m : ℕ} (x : Fin m → V) : ℂ :=
  ∏ i, B (x i) (x i)

/-- The source's exact cyclic product, with its final edge back to the first. -/
def closedCycle (B : HermitianForm V) {m : ℕ} (x : Fin m → V) : ℂ :=
  ∏ i, B (x i) (x (finRotate m i)) / B (x i) (x i)

theorem reverseProduct_succ (B : HermitianForm V) {m : ℕ} (x : Fin (m + 1) → V) :
    reverseProduct B x = reverseProduct B (fun i : Fin m => x i.succ) *
      projector B (x 0) := by
  simp only [reverseProduct, List.ofFn_succ, List.reverse_cons, List.prod_append,
    List.prod_singleton]

theorem openEdges_succ (B : HermitianForm V) {n : ℕ} (x : Fin (n + 2) → V) :
    openEdges B x = B (x 0) (x 1) *
      openEdges B (fun i : Fin (n + 1) => x i.succ) := by
  rw [openEdges, Fin.prod_univ_succ]
  rfl

theorem diagonals_succ (B : HermitianForm V) {m : ℕ} (x : Fin (m + 1) → V) :
    diagonals B x = B (x 0) (x 0) * diagonals B (fun i : Fin m => x i.succ) := by
  exact Fin.prod_univ_succ _

/-- The open operator chain is a literal rank-one map from its first to last
representative. This is the induction step that fixes the ordering. -/
theorem reverseProduct_rankOne (B : HermitianForm V) (n : ℕ) (x : Fin (n + 1) → V) :
    reverseProduct B x = (openEdges B x / diagonals B x) •
      rankOne B (x (Fin.last n)) (x 0) := by
  induction n with
  | zero => simp [reverseProduct, openEdges, diagonals, projector]
  | succ n ih =>
    rw [reverseProduct_succ, ih, projector, smul_mul_assoc, mul_smul_comm,
      rankOne_mul, smul_smul, smul_smul, openEdges_succ, diagonals_succ B x]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, Fin.succ_zero_eq_one]
    ring

theorem closedCycle_eq_close (B : HermitianForm V) {n : ℕ} (x : Fin (n + 1) → V) :
    closedCycle B x =
      (openEdges B x * B (x (Fin.last n)) (x 0)) / diagonals B x := by
  unfold closedCycle
  rw [Finset.prod_div_distrib, Fin.prod_univ_castSucc]
  simp only [finRotate_last]
  have hedge (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simp only [hedge]
  rfl

/-- Normalized cycles and operator products ignore a global form factor,
including the source's opposite noncompact signature convention. -/
theorem closedCycle_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0)
    {m : ℕ} (x : Fin m → V) : closedCycle (c • B) x = closedCycle B x := by
  unfold closedCycle
  apply Finset.prod_congr rfl
  intro i _
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

theorem reverseProduct_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0)
    {m : ℕ} (x : Fin m → V) : reverseProduct (c • B) x = reverseProduct B x := by
  simp only [reverseProduct, projector_form_scale B c hc]

section Finite
variable [FiniteDimensional ℂ V]

/-- Every nonempty finite sequence, without any endomorphism commutativity. -/
theorem trace_reverseProduct (B : HermitianForm V) (n : ℕ) (x : Fin (n + 1) → V) :
    LinearMap.trace ℂ V (reverseProduct B x) = closedCycle B x := by
  rw [reverseProduct_rankOne, map_smul, rankOne_trace, smul_eq_mul, closedCycle_eq_close]
  ring

/-- Full homogeneous CDI3195–3219 identity; only the source's diagonal
nonnull domain is imposed. Nonzero adjacent pairings are unnecessary here. -/
theorem closed_cycle_projector_trace (B : HermitianForm V) {m : ℕ} (hm : 0 < m)
    (x : Fin m → V) (_hd : ∀ i, B (x i) (x i) ≠ 0) :
    closedCycle B x = LinearMap.trace ℂ V (reverseProduct B x) := by
  cases m with
  | zero => omega
  | succ n => exact (trace_reverseProduct B n x).symm

end Finite

open HermitianCycles

def reverseMatrixProduct (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous) :
    TraceProjectorDraft.Operator :=
  (List.ofFn (fun i => TraceProjectorDraft.projector compact (x i))).reverse.prod

/-- The matrix product and generic endomorphism product are identical data. -/
theorem reverseMatrixProduct_toLin (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous) :
    Matrix.toLin' (reverseMatrixProduct compact x) = reverseProduct (signedForm compact) x := by
  change Matrix.toLinAlgEquiv'
    ((List.ofFn (fun i => TraceProjectorDraft.projector compact (x i))).reverse.prod) = _
  rw [map_list_prod, List.map_reverse, List.map_ofFn]
  unfold reverseProduct
  congr 2
  apply congrArg List.ofFn
  funext i
  exact signed_matrix_projector compact (x i)

theorem actual_cycle_eq_generic (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous) :
    ClosedCycles.closedCycle compact x = closedCycle (signedForm compact) x := by
  simp only [ClosedCycles.closedCycle, ClosedCycles.permutationCycle, closedCycle,
    signedForm_apply]

/-- Actual signed matrices, every length at least one and every nonnull line. -/
theorem matrix_cycle_trace (compact : Bool) {m : ℕ} (hm : 0 < m)
    (x : Fin m → Homogeneous) (hd : ∀ i, signedHermitian compact (x i) (x i) ≠ 0) :
    ClosedCycles.closedCycle compact x = Matrix.trace (reverseMatrixProduct compact x) := by
  rw [actual_cycle_eq_generic, closed_cycle_projector_trace (signedForm compact) hm x
    (by simpa only [signedForm_apply] using hd)]
  rw [← reverseMatrixProduct_toLin, Matrix.trace_toLin'_eq]

/-- The affine clause of CDI3195–3219, on exactly the pre-existing signed
cycle domain: m≥2, nonzero diagonals, and nonzero adjacent pairings. -/
theorem affine_closed_cycle_projector_trace (compact : Bool) {m : ℕ}
    (u : Fin m → Affine)
    (hd : ClosedCycles.ClosedCycleDomain compact (fun i => affineLift (u i))) :
    ClosedCycles.closedCycle compact (fun i => affineLift (u i)) =
        Matrix.trace (reverseMatrixProduct compact (fun i => affineLift (u i))) ∧
    (∏ i, signedDenominator compact (u i) (u (finRotate m i)) /
      signedDenominator compact (u i) (u i)) =
        Matrix.trace (reverseMatrixProduct compact (fun i => affineLift (u i))) := by
  have h := matrix_cycle_trace compact (lt_of_lt_of_le (by decide : 0 < 2) hd.1)
    (fun i => affineLift (u i)) (fun i => (hd.2 i).1)
  exact ⟨h, (ClosedCycles.closedCycle_affine compact u).symm.trans h⟩

end Concise.ClosedProjectorCyclesDraft
