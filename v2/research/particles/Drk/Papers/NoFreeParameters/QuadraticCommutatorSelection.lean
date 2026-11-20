import Drk.Papers.NoFreeParameters.ReturnConstructionConnections
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Paper extract: the scalar quadratic of A + trace(A) I forces A to be
nonsingular; the pair-block range then supplies the dimension bound.
Unit-anchor and same-generator trace give the exact positive dimension.
Retained declarations and proofs are unchanged.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuadraticCommutatorSelection

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem idempotent_trace_ne_neg_half (P : Matrix n n ℂ)
    (hP : P * P = P) : P.trace ≠ -(1 / 2 : ℂ) := by
  have hf : IsIdempotentElem P.toLin' := by
    change P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have hp := LinearMap.IsIdempotentElem.isProj_range P.toLin' hf
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  intro hneg
  have hre := congrArg Complex.re (ht.symm.trans hneg)
  norm_num at hre
  have hnonneg : (0 : ℝ) ≤ Module.finrank ℂ (LinearMap.range P.toLin') := Nat.cast_nonneg _
  linarith

/-- A scalar nonzero square of A + trace(A) I already forces A nonsingular.
No skewness, trace balance, determinant preservation or rank bound is assumed. -/
-- Review role: BRIDGE | QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic
theorem det_ne_zero_of_shifted_quadratic (A : Matrix n n ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : (A + A.trace • 1) * (A + A.trace • 1) = c • 1) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let t := A.trace
  have hQv : (A + t • 1).mulVec v = t • v := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, hAv]
  have hcv : (t * t) • v = c • v := by
    calc
      _ = (A + t • 1).mulVec ((A + t • 1).mulVec v) := by
        rw [hQv, Matrix.mulVec_smul, hQv, smul_smul]
      _ = c • v := by
        rw [Matrix.mulVec_mulVec, hquad, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hct : c = t * t := (smul_left_injective ℂ hv hcv).symm
  have ht : t ≠ 0 := by
    intro hz
    exact hc (by simp [hct, hz])
  have hexpand : (A + t • 1) * (A + t • 1) =
      A * A + (2 * t) • A + (t * t) • 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      smul_add, smul_smul, two_mul, add_smul, add_assoc]
  have hx : A * A + (2 * t) • A + (t * t) • 1 = (t * t) • 1 := by
    rw [← hexpand]
    simpa only [hct] using hquad
  have hz : A * A + (2 * t) • A = 0 :=
    add_right_cancel (hx.trans (zero_add _).symm)
  have hA : A * A = (-(2 * t)) • A := by
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz
  let k : ℂ := (-(2 * t))⁻¹
  have hk : k * k * (-(2 * t)) = k := by
    dsimp [k]
    field_simp
  let P : Matrix n n ℂ := k • A
  have hP : P * P = P := by
    dsimp [P]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hA, smul_smul, hk]
  have hPtrace : P.trace = -(1 / 2 : ℂ) := by
    simp only [P, Matrix.trace_smul, smul_eq_mul]
    change (-(2 * t))⁻¹ * t = -(1 / 2 : ℂ)
    field_simp
  exact idempotent_trace_ne_neg_half P hP hPtrace

/-- A nonzero carried anchor excludes the empty tangent carrier, without
assuming that the carrier already has two coordinates. -/
-- Review role: SUPPORT | QuadraticCommutatorSelection.dimension_pos_of_nonzero_anchor
theorem dimension_pos_of_nonzero_anchor {m : ℕ} (u : Fin m → ℂ) (hu : u ≠ 0) :
    0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst m
  apply hu
  funext i
  exact Fin.elim0 i

/-- A unit carried anchor supplies the same positive-dimension conclusion. -/
-- Review role: SUPPORT | QuadraticCommutatorSelection.dimension_pos_of_unit_anchor
theorem dimension_pos_of_unit_anchor {m : ℕ} (u : Fin m → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) : 0 < m := by
  apply dimension_pos_of_nonzero_anchor u
  intro hz
  simp [hz] at hu

/-- Starting in arbitrary positive dimension, trace balance of the SAME
intrinsic generator excludes dimension one. The quadratic supplies the upper
bound; kernel return alone is not asserted to supply trace balance. -/
-- Review role: ALTERNATIVE | QuadraticCommutatorSelection.dimension_eq_two_of_trace_zero
theorem dimension_eq_two_of_trace_zero {m : ℕ} (hm : 0 < m)
    (u v : Fin m → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1)
    (htrace : (CommutatorSelection.tangentGenerator u v).trace = 0) : m = 2 := by
  cases m with
  | zero => omega
  | succ k =>
      exact ReturnConstructionConnections.dimension_two_of_positive_commutator
        u v c hc htrace hquad

end Drk.FPL.QuadraticCommutatorSelection
