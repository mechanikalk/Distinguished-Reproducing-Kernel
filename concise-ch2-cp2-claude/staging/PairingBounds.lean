import SqrtEntry
import Mathlib.Data.Nat.Pairing
namespace Concise.RoundtripReductionDraft

theorem pair_left_le (a b : Nat) : a ≤ Nat.pair a b := by
  delta Nat.pair
  by_cases h : a<b
  · rw [if_pos h]
    exact Nat.le_add_left _ _
  · rw [if_neg h]
    exact Nat.le_trans (Nat.le_add_left a (a*a)) (Nat.le_add_right _ _)

theorem self_le_square (n : Nat) : n ≤ n*n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ n => exact Nat.le_mul_of_pos_left (n+1) (Nat.zero_lt_succ n)

theorem pair_right_le (a b : Nat) : b ≤ Nat.pair a b := by
  delta Nat.pair
  by_cases h : a<b
  · rw [if_pos h]
    exact Nat.le_trans (self_le_square b) (Nat.le_add_right _ _)
  · rw [if_neg h]
    exact Nat.le_add_left _ _

theorem code_child_lt {x p fuel k r : Nat} (hx : x≤p) (hk : 0<k) (hr : 0<r)
    (hc : k*p+r < fuel+1) : x<fuel := by
  have hp : p≤k*p := Nat.le_mul_of_pos_left p hk
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.le_trans hx hp) (Nat.lt_add_of_pos_right hr))
    (Nat.le_of_lt_succ hc)

theorem square_add_one (q : Nat) : (q+1)*(q+1)=q*q+(q+q+1) := by
  rw [Nat.mul_succ, add_mul q 1 q, Nat.one_mul, Nat.add_assoc, Nat.add_assoc q q 1]

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.pair_left_le
#print axioms Concise.RoundtripReductionDraft.self_le_square
#print axioms Concise.RoundtripReductionDraft.pair_right_le
#print axioms Concise.RoundtripReductionDraft.code_child_lt
#print axioms Concise.RoundtripReductionDraft.square_add_one
