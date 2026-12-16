import ConstructiveBounds
namespace Concise.RoundtripReductionDraft

theorem shift_left_eq (a b : Nat) : a <<< b = a*2^b := by
  induction b generalizing a with
  | zero => exact (Nat.mul_one a).symm
  | succ b ih =>
    change (2*a) <<< b = a*2^(b+1)
    rw [ih, Nat.pow_succ, Nat.mul_comm 2 a, mul_assoc, Nat.mul_comm 2 (2^b)]

theorem one_shiftLeft (b : Nat) : 1 <<< b = 2^b :=
  (shift_left_eq 1 b).trans (Nat.one_mul _)

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.shift_left_eq
#print axioms Concise.RoundtripReductionDraft.one_shiftLeft
