import Drk.Papers.NoFreeParameters.ContrapositiveSelection

/-!
Independent checks for the alternative route. The existing default checks and
forward route are unchanged. These tests distinguish the higher-dimensional
obstruction from the surviving two-dimensional rates and the b = 0 endpoint.
-/

noncomputable section
open Drk.DRK Drk.DRK.ReturnInvariant Drk.FPL.ContrapositiveSelection

-- Trace-balanced rates in CH3 and CH4 have different squared frequencies.
example : (1 : ℝ) ^ 2 ≠ (-1 / 2 : ℝ) ^ 2 :=
  squared_rates_ne_of_balance (m := 2) (by norm_num) (by norm_num) (by norm_num)

example : (1 : ℝ) ^ 2 ≠ (-1 / 3 : ℝ) ^ 2 :=
  squared_rates_ne_of_balance (m := 3) (by norm_num) (by norm_num) (by norm_num)

-- Opposite rates in dimension two meet balance and have equal squares.
example : (1 : ℝ) + 1 * (-1) = 0 ∧ (1 : ℝ) ^ 2 = (-1 : ℝ) ^ 2 := by
  norm_num

section Kernel
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

-- Actual eigenmode formulas, not a separately returned coordinate kernel.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : Q u = Complex.I • u) (hs : Q v = (-Complex.I / 2) • v) :
    ∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0 := by
  apply kernel_defect_of_dimension_ne_two Q hQ hb hu hv
    (r := 1) (s := -1 / 2) (n := 3)
  · simpa using hr
  · have hrate : (((-1 / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I / 2 := by
      push_cast
      ring
    simpa only [hrate] using hs
  · norm_num
  · norm_num
  · norm_num
  · norm_num

-- The theorem handles every higher n, not only the numeric examples.
example (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b r s : ℝ} (hb : b ≠ 0) {u v : H} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : Q u = ((r : ℂ) * Complex.I) • u)
    (hs : Q v = ((s : ℂ) * Complex.I) • v) (hs0 : s ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (hbalance : r + ((n - 1 : ℕ) : ℝ) * s = 0) :
    ¬ KernelTransport.ReturnsKernel (twoTerm Q a b) := by
  obtain ⟨z, w, hdefect⟩ := kernel_defect_of_dimension_ne_two Q hQ hb hu hv hr hs
    hs0 (by omega : 2 ≤ n) hbalance (by omega)
  exact not_returns_of_defect_ne_zero _ hdefect

-- b ≠ 0 is necessary for this obstruction: the identity endpoint returns K.
example (Q : H →L[ℂ] H) : KernelTransport.ReturnsKernel (twoTerm Q 1 0) := by
  rw [returns_iff_gram]
  simp [twoTerm]
  change star (1 : H →L[ℂ] H) = 1
  simp

end Kernel

#print axioms squared_rates_ne_of_balance
#print axioms kernel_defect_of_frequency_mismatch
#print axioms kernel_defect_of_dimension_ne_two
#print axioms dimension_two_of_exact_return
#print axioms exact_return_of_transition
#print axioms dimension_two_of_transition
