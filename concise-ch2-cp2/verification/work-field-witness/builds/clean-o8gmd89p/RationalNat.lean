/-! Elementary natural arithmetic with explicit axiom-free proofs for the
    rearrangements and cancellations used in signed fractions. -/
set_option autoImplicit false
namespace Concise.FieldModel.Rational.N

theorem add_mul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem mul_left_comm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

theorem mul_right_comm (a b c : Nat) : a*b*c = a*c*b := by
  rw [mul_assoc, Nat.mul_comm b c, mul_assoc]

theorem add_left_cancel {a b c : Nat} (h : a+b = a+c) : b = c :=
  (Nat.lt_trichotomy b c).elim
    (fun l => (Nat.ne_of_lt (Nat.add_lt_add_left l a) h).elim)
    (fun r => r.elim id (fun l => (Nat.ne_of_lt (Nat.add_lt_add_left l a) h.symm).elim))

theorem add_right_cancel {a b c : Nat} (h : b+a = c+a) : b = c :=
  add_left_cancel ((Nat.add_comm a b).trans (h.trans (Nat.add_comm c a)))

theorem add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b-a) = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ b => rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

theorem sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b-a :=
  Nat.lt_of_add_lt_add_left
    (show a + 0 < a + (b-a) by rw [add_sub_of_le (Nat.le_of_lt h)] ; exact h)

#print axioms add_mul
#print axioms mul_assoc
#print axioms mul_left_comm
#print axioms mul_right_comm
#print axioms add_left_cancel
#print axioms add_right_cancel
#print axioms add_sub_of_le
#print axioms sub_pos_of_lt
end Concise.FieldModel.Rational.N
