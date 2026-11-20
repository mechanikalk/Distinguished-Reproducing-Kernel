import Drk.Papers.NoFreeParameters.CommutatorSelection

/-!
Paper extract: positive dimension, trace balance, and the same nonzero
pair-generator quadratic select dimension two. This theorem and its proof
are unchanged; the independent represented-flow pipeline is omitted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ReturnConstructionConnections

/-- Positive complex dimension suffices; trace balance and the same nonzero
quadratic exclude the one-dimensional candidate as part of the proof. -/
-- Review role: ALTERNATIVE | ReturnConstructionConnections.dimension_two_of_positive_commutator
theorem dimension_two_of_positive_commutator {m : ℕ}
    (u v : Fin (m + 1) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (htrace : (CommutatorSelection.tangentGenerator u v).trace = 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) : m + 1 = 2 := by
  have hle := CommutatorSelection.dimension_le_two u v c hc htrace hquad
  simp only [Fintype.card_fin] at hle
  cases m with
  | zero =>
    have hz : CommutatorSelection.tangentGenerator u v (0 : Fin 1) 0 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using htrace
    have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hquad
    have hbad : (0 : ℂ) = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, hz] using hentry
    exact False.elim (hc hbad.symm)
  | succ m => omega

end Drk.FPL.ReturnConstructionConnections
