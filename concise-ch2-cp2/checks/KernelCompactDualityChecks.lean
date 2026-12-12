import Drk.Papers.NoFreeParameters.KernelCompactDuality

open Drk.FPL KernelCompactDuality KernelJetCarrier

#print axioms dual_apply
#print axioms dual_dual
#print axioms dual_involutive
#print axioms dual_injective
#print axioms dualEquiv_apply
#print axioms dual_eq_iff_eq_dual
#print axioms dual_ne_zero_iff
#print axioms dual_mul_reflected
#print axioms overlap_neg_right
#print axioms dual_kernel
#print axioms kernel_determined_by_dual
#print axioms exists_unique_kernel_dual
#print axioms noncompact_ne_zero
#print axioms canonical_reciprocal_cancellation
#print axioms noncompact_totalized_pole
#print axioms dual_coordinateTransport
#print axioms dual_invariant
#print axioms dual_invariant_iff

-- The same operation recovers the canonical opposite face in both directions.
example (compact : Bool) :
    dual (kernel (n := Fin 2) compact 3) = kernel (!compact) 3 ∧
      dual (dual (kernel (n := Fin 2) compact 3)) = kernel compact 3 :=
  ⟨dual_kernel compact 3, dual_dual _⟩

-- Reciprocal cancellation at an actual interior probe has a valid denominator.
example : kernel (n := Fin 2) true 3 ![1 / 2, 0] ![-1 / 2, 0] *
    kernel false 3 ![1 / 2, 0] ![1 / 2, 0] = 1 := by
  convert canonical_reciprocal_cancellation 3
    (![1 / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0]
    (by norm_num [overlap, Fin.sum_univ_two, map_ofNat]) using 1
  norm_num

-- An arbitrary matrix invariance propagates by duality, not a second assumption.
example (R : Matrix (Fin 2) (Fin 2) ℂ) (K : ChartKernel (Fin 2))
    (h : ∀ z w, K (R.mulVec z) (R.mulVec w) = K z w) :
    ∀ z w, dual K (R.mulVec z) (R.mulVec w) = dual K z w :=
  dual_invariant R K h
