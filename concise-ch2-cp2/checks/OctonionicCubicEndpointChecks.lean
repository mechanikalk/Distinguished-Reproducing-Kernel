-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicCubicEndpoint

/-! Full eight-coordinate controls, including nonassociativity. No quaternion
subalgebra restriction or associative octonion multiplication is introduced. -/

noncomputable section
open Filter Drk.FPL OctonionicBoundaryObstruction OctonionicCubicEndpoint
open scoped Topology BigOperators

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

@[local simp] private theorem vec_five {α : Type*} {n : ℕ}
    (x : α) (v : Fin (n + 5) → α) : Matrix.vecCons x v 5 = v 4 := rfl
@[local simp] private theorem vec_six {α : Type*} {n : ℕ}
    (x : α) (v : Fin (n + 6) → α) : Matrix.vecCons x v 6 = v 5 := rfl
@[local simp] private theorem vec_seven {α : Type*} {n : ℕ}
    (x : α) (v : Fin (n + 7) → α) : Matrix.vecCons x v 7 = v 6 := rfl

-- This carrier really is nonassociative; all endpoint proofs keep the
-- parenthesization of the Fano product rather than changing it silently.
example : octMul (octMul (axis 1) (axis 2)) (axis 3) = -(axis 6) ∧
    octMul (axis 1) (octMul (axis 2) (axis 3)) = axis 6 := by
  constructor <;> apply Prod.ext
  all_goals norm_num [axis, OctonionicCubicEndpoint.one, octMul, cross, gram, Fin.sum_univ_succ]

-- Two further Fano directions test the actual order one-conj(q)*p.
example : kernel (marker 3 (1 / 2)) (marker 7 (1 / 2)) =
    (256 / 289, ![64 / 289, 0, 0, 0, 0, 0, 0]) := by
  apply Prod.ext
  · norm_num [kernel, marker, axis, OctonionicCubicEndpoint.one, normSq, octMul, octConj, gram, cross,
      Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> norm_num [kernel, marker, axis, OctonionicCubicEndpoint.one, normSq, octMul, octConj,
      gram, cross, Fin.sum_univ_succ]

example (a : Fin 8) : kernel (marker a (1 / 2)) (marker a (1 / 2)) =
    (64 / 27, 0) := by
  rw [axis_diagonal a (1 / 2) (by norm_num)]
  norm_num

-- The seventh imaginary axis is retained; its own response has norm9 and
-- the other seven axes each have norm1, giving the full sum16.
example : (fun a : Fin 8 => normSq (firstSection a (axis 7))) =
    ![1, 1, 1, 1, 1, 1, 1, 9] := by
  funext a
  rw [firstSection_normSq]
  fin_cases a <;> norm_num [normSq, gram, axis, coordinate, Fin.sum_univ_succ]

example : normSq (sectionDifference 0 (1 / 2) OctonionicCubicEndpoint.one) = 196 ∧
    normSq (firstSection 0 OctonionicCubicEndpoint.one) = 9 := by
  constructor <;>
    norm_num [sectionDifference, kernel, marker, axis, OctonionicCubicEndpoint.one, normSq, firstSection,
      coordinate, octConj, octMul, cross, gram, Fin.sum_univ_succ]

-- t=0 is totalized to0 and is not the punctured first-order limit.
example : sectionDifference 0 0 OctonionicCubicEndpoint.one = 0 ∧ firstSection 0 OctonionicCubicEndpoint.one = (3, 0) := by
  constructor
  · simp [sectionDifference]
  · apply Prod.ext
    · norm_num [firstSection, coordinate, OctonionicCubicEndpoint.one, axis, octMul, octConj, gram]
    · funext i
      fin_cases i <;> norm_num [firstSection, coordinate, OctonionicCubicEndpoint.one, axis, octMul, octConj, cross]

example : denominator 7 (1 / 2) (axis 7) = 1 / 4 ∧
    normSq (sectionDifference 7 (1 / 2) (axis 7)) ≤ 43264 := by
  constructor
  · norm_num [denominator, coordinate, normSq, gram, axis, Fin.sum_univ_succ]
  · exact sectionDifference_normSq_le 7 (1 / 2) (axis 7)
      (by norm_num [normSq, gram, axis, Fin.sum_univ_succ]) (by norm_num) (by norm_num)

example {ι : Type*} {L : Filter ι} (t : ι → ℝ)
    (ht : Tendsto t L (𝓝 0)) (hne : ∀ᶠ i in L, t i ≠ 0) :
    Tendsto (fun i => normSq (sectionDifference 7 (t i) (axis 7))) L (𝓝 9) := by
  convert sectionDifference_normSq_tendsto 7 (axis 7) t ht hne using 1
  rw [firstSection_normSq]
  norm_num [coordinate, normSq, gram, axis, Fin.sum_univ_succ]

example (a : Fin 8) (t : ℝ) : sectionDifference a t 0 = 0 ∧ firstSection a 0 = 0 := by
  constructor
  · simp [sectionDifference, kernel_zero_left]
  · apply Prod.ext
    · fin_cases a <;> simp [firstSection, coordinate, octConj, octMul, gram]
    · funext i
      fin_cases i <;> simp [firstSection, octConj, octMul, cross]

-- Exact full-valued kernel return determines the same real carrier Gram;
-- no metric-preservation premise is supplied separately.
example (R : Horizontal → Horizontal)
    (hreturn : ∀ p q, kernel (R p) (R q) = kernel p q) (p q : Horizontal) :
    (R q).1 * (R p).1 + gram (R q).2 (R p).2 =
      q.1 * p.1 + gram q.2 p.2 := by
  have h := congrArg Prod.fst (ordered_pair_eq_of_kernel_eq (hreturn p q))
  simpa [octMul, octConj, gram] using h

-- The totalized zero value is included in reconstruction, rather than
-- discarded by an unproved denominator-nonzero assumption.
example (p q : Horizontal) (hzero : kernel p q = 0) :
    octMul (octConj q) p = OctonionicCubicEndpoint.one := by
  have hunit : kernel OctonionicCubicEndpoint.one OctonionicCubicEndpoint.one = 0 := by
    simp [kernel, OctonionicCubicEndpoint.one, octMul, octConj, normSq, gram, cross]
  have h := ordered_pair_eq_of_kernel_eq (hzero.trans hunit.symm)
  simpa [OctonionicCubicEndpoint.one, octMul, octConj, gram, cross] using h

#print axioms Drk.FPL.OctonionicCubicEndpoint.ordered_pair_eq_of_kernel_eq
#print axioms Drk.FPL.OctonionicCubicEndpoint.normSq_nonneg
#print axioms Drk.FPL.OctonionicCubicEndpoint.normSq_smul
#print axioms Drk.FPL.OctonionicCubicEndpoint.normSq_conj
#print axioms Drk.FPL.OctonionicCubicEndpoint.one_mul
#print axioms Drk.FPL.OctonionicCubicEndpoint.mul_one
#print axioms Drk.FPL.OctonionicCubicEndpoint.conj_mul_self
#print axioms Drk.FPL.OctonionicCubicEndpoint.axis_product_normSq
#print axioms Drk.FPL.OctonionicCubicEndpoint.marker_normSq
#print axioms Drk.FPL.OctonionicCubicEndpoint.kernel_zero_left
#print axioms Drk.FPL.OctonionicCubicEndpoint.kernel_zero_right
#print axioms Drk.FPL.OctonionicCubicEndpoint.kernel_conj
#print axioms Drk.FPL.OctonionicCubicEndpoint.axis_denominator
#print axioms Drk.FPL.OctonionicCubicEndpoint.kernel_axis
#print axioms Drk.FPL.OctonionicCubicEndpoint.axis_diagonal
#print axioms Drk.FPL.OctonionicCubicEndpoint.firstSection_normSq
#print axioms Drk.FPL.OctonionicCubicEndpoint.sum_firstSection_normSq
#print axioms Drk.FPL.OctonionicCubicEndpoint.sectionDifference_eq
#print axioms Drk.FPL.OctonionicCubicEndpoint.sectionDifference_normSq
#print axioms Drk.FPL.OctonionicCubicEndpoint.sectionDifference_tendsto
#print axioms Drk.FPL.OctonionicCubicEndpoint.normSq_continuous
#print axioms Drk.FPL.OctonionicCubicEndpoint.sectionDifference_normSq_tendsto
#print axioms Drk.FPL.OctonionicCubicEndpoint.denominator_bounds
#print axioms Drk.FPL.OctonionicCubicEndpoint.sectionDifference_normSq_le
