import Drk.Papers.NoFreeParameters.CommutatorSelection

noncomputable section
namespace Drk.FPL.CommutatorSelection

/-- The candidate need only have positive complex dimension. The one-dimensional
case is excluded by trace balance and the same nonzero quadratic, so a separate
lower-bound-by-two assumption is unnecessary. -/
theorem dimension_two_of_positive_candidate {m : ℕ}
    (u v : Fin (m + 1) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (htrace : (tangentGenerator u v).trace = 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1) : m + 1 = 2 := by
  have hle := dimension_le_two u v c hc htrace hquad
  simp only [Fintype.card_fin] at hle
  cases m with
  | zero =>
    have hz : tangentGenerator u v (0 : Fin 1) 0 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using htrace
    have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hquad
    have hbad : (0 : ℂ) = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, hz] using hentry
    exact False.elim (hc hbad.symm)
  | succ m => omega

#print axioms dimension_two_of_positive_candidate
end Drk.FPL.CommutatorSelection
