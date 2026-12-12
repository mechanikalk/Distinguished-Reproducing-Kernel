import Concise.ComplexInterpretation
import Drk.Papers.NoFreeParameters.KernelJetCarrier

/-! The signed complex kernels interpreted from the finite polynomial proof.

Every law in the algebraic interpretation is supplied by the existing complex
operations. No semiring laws or expansion formula are hypotheses of the kernel
endpoints. The polynomial identity is obtained from the Init-only certificate;
these interpretation theorems retain the separately audited complex foundation.
The noncompact inverse is totalized, and ordinary cancellation retains its
nonzero-denominator condition.
-/

noncomputable section
namespace Concise.KernelFromCore

open PolynomialSemanticsCore
open Drk.FPL.KernelJetCarrier

theorem complex_power (x : ℂ) (n : Nat) :
    power complexInterpretation x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change power complexInterpretation x n * x = x ^ (n + 1)
    rw [ih, pow_succ]

theorem complex_repeatAdd (n : Nat) (a : ℂ) :
    repeatAdd complexInterpretation n a = (n : ℂ) * a := by
  induction n with
  | zero => simp [repeatAdd, complexInterpretation]
  | succ n ih =>
    change a + repeatAdd complexInterpretation n a = ((n + 1 : Nat) : ℂ) * a
    rw [ih, Nat.cast_add, Nat.cast_one, _root_.add_mul, _root_.one_mul]
    exact _root_.add_comm _ _

/-- The ten rows are the checked multiplication table, evaluated in ℂ. -/
def tableValue (x y : ℂ) : ℂ :=
  evaluateTable complexInterpretation x y CompactCubicCore.table

theorem cube_as_table (x y : ℂ) : (1 + x + y) ^ 3 = tableValue x y :=
  (complex_power (1 + x + y) 3).symm.trans
    (cubic_certificate complexInterpretation x y)

/-- The compact chart kernel is the interpreted finite certificate. This
proof does not call the previous complex-valued cubic expansion theorem. -/
theorem compact_kernel (z w : Fin 2 → ℂ) :
    kernel true 3 z w = tableValue (z 0 * star (w 0)) (z 1 * star (w 1)) := by
  simpa [kernel, overlap, Fin.sum_univ_two, ← _root_.add_assoc] using
    cube_as_table (z 0 * star (w 0)) (z 1 * star (w 1))

/-- The noncompact denominator is the same certified polynomial with both
variables negated. No value at a pole is interpreted as an analytic limit. -/
theorem noncompact_kernel (z w : Fin 2 → ℂ) :
    kernel false 3 z w =
      (tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))))⁻¹ := by
  have h := congrArg (fun a : ℂ => a⁻¹)
    (cube_as_table (-(z 0 * star (w 0))) (-(z 1 * star (w 1))))
  simpa only [kernel, Bool.false_eq_true, if_false, overlap, Fin.sum_univ_two,
    sub_eq_add_neg, neg_add_rev, _root_.add_comm, _root_.add_left_comm,
    _root_.add_assoc] using h

theorem signed_kernel (compact : Bool) (z w : Fin 2 → ℂ) :
    kernel compact 3 z w =
      if compact then tableValue (z 0 * star (w 0)) (z 1 * star (w 1))
      else (tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))))⁻¹ := by
  cases compact
  · exact noncompact_kernel z w
  · exact compact_kernel z w

/-- Ordinary reciprocal cancellation is proved on its exact legal domain. -/
theorem noncompact_cancellation (z w : Fin 2 → ℂ) (h : 1 - overlap z w ≠ 0) :
    kernel false 3 z w *
      tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))) = 1 := by
  have ht : tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))) =
      (1 - overlap z w) ^ 3 := by
    simpa only [overlap, Fin.sum_univ_two, sub_eq_add_neg, neg_add_rev,
      _root_.add_comm, _root_.add_left_comm, _root_.add_assoc] using
      (cube_as_table (-(z 0 * star (w 0))) (-(z 1 * star (w 1)))).symm
  rw [ht]
  exact inv_mul_cancel₀ (pow_ne_zero 3 h)

end Concise.KernelFromCore
