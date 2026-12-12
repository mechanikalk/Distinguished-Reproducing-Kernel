import ConstructiveSqrt
namespace Concise.RoundtripReductionDraft

theorem sqrt_lower (n : Nat) : Nat.sqrt n*Nat.sqrt n ≤ n := by
  rw [Nat.sqrt]
  by_cases hn : n≤1
  · rw [if_pos hn]
    cases n with
    | zero => exact Nat.zero_le 0
    | succ n =>
      cases n with
      | zero => exact Nat.le_refl 1
      | succ n => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn))
  · rw [if_neg hn]
    exact sqrt_iter_lower _ _

/-- The exact general invariant needed for the pinned initial guess; a
hypothesis here is supplied by a separate logarithm bound, not by the public
roundtrip endpoint. -/
theorem sqrt_upper_of_initial (n : Nat)
    (hi : n < ((1 <<< (n.log2/2+1))+1)*((1 <<< (n.log2/2+1))+1)) :
    n < (Nat.sqrt n+1)*(Nat.sqrt n+1) := by
  rw [Nat.sqrt]
  by_cases hn : n≤1
  · rw [if_pos hn]
    cases n with
    | zero => exact Nat.zero_lt_succ 0
    | succ n =>
      cases n with
      | zero => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
      | succ n => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn))
  · rw [if_neg hn]
    exact sqrt_iter_upper _ _ hi

theorem sqrt_unique_of_upper (n q : Nat)
    (hu : n<(Nat.sqrt n+1)*(Nat.sqrt n+1))
    (hlo : q*q ≤ n) (hhi : n<(q+1)*(q+1)) : Nat.sqrt n=q := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact Nat.not_le_of_gt hhi
      (Nat.le_trans (Nat.mul_self_le_mul_self h) (sqrt_lower n))
  · apply Nat.le_of_not_gt
    intro h
    exact Nat.not_le_of_gt hu
      (Nat.le_trans (Nat.mul_self_le_mul_self h) hlo)

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.sqrt_lower
#print axioms Concise.RoundtripReductionDraft.sqrt_upper_of_initial
#print axioms Concise.RoundtripReductionDraft.sqrt_unique_of_upper
