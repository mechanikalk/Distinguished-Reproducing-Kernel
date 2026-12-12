import ConstructiveBounds
namespace Concise.RoundtripReductionDraft

theorem amgm_left_expand (a b : Nat) :
    4*(a+1)*(b+1) = 4*a*b + (4*a+4*b+4) := by
  rw [Nat.mul_succ 4 a, Nat.mul_succ (4*a+4) b, add_mul,
    Nat.add_assoc (4*a*b) (4*b) (4*a+4), Nat.add_left_comm (4*b) (4*a) 4,
    ← Nat.add_assoc (4*a) (4*b) 4]

theorem square_add_two (x : Nat) : (x+2)*(x+2) = x*x+(4*x+4) := by
  rw [Nat.mul_add, add_mul x 2 x, Nat.mul_comm (x+2) 2, Nat.mul_add,
    Nat.add_assoc (x*x) (2*x) (2*x+2*2), ← Nat.add_assoc (2*x) (2*x) (2*2)]
  exact congrArg (fun t => x*x+(t+4)) (add_mul 2 2 x).symm

theorem amgm_right_expand (a b : Nat) :
    ((a+1)+(b+1))*((a+1)+(b+1)) = (a+b)*(a+b)+(4*a+4*b+4) := by
  have he : (a+1)+(b+1) = (a+b)+2 :=
    (Nat.add_assoc a 1 (b+1)).trans
      ((congrArg (Nat.add a) (Nat.add_left_comm 1 b 1)).trans (Nat.add_assoc a b 2).symm)
  rw [he, square_add_two, Nat.mul_add 4 a b]

theorem arithmetic_amgm (a b : Nat) : 4*a*b ≤ (a+b)*(a+b) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    exact Nat.zero_le _
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero]
      exact Nat.zero_le _
    | succ b =>
      rw [amgm_left_expand, amgm_right_expand]
      exact Nat.add_le_add_right (ih b) _

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.amgm_left_expand
#print axioms Concise.RoundtripReductionDraft.amgm_right_expand
#print axioms Concise.RoundtripReductionDraft.arithmetic_amgm

#print axioms Concise.RoundtripReductionDraft.square_add_two
