import ConstructiveSqrt
import ConstructiveShift
namespace Concise.RoundtripReductionDraft

/-- The literal fuel recursor in pinned Nat.log2; its diagonal is definitionally
that existing function. It is a proof interface, not a changed logarithm. -/
noncomputable def logFuel (fuel n : Nat) : Nat :=
  fuel.rec (fun _ => 0) (fun _ ih n => (Nat.ble 2 n).rec 0 ((ih (n/2)).succ)) n

theorem half_lt (n : Nat) (hn : 2≤n) : n/2<n := by
  have hlo : 2*(n/2)≤n := by
    calc
      _ ≤ 2*(n/2)+n%2 := Nat.le_add_right _ _
      _ = n := division_decomposition n 2 (by decide)
  cases he : n/2 with
  | zero => exact Nat.lt_of_lt_of_le (by decide : 0<2) hn
  | succ q =>
    have hq : q+1 < 2*(q+1) := by
      rw [two_mul]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ q)
    rw [he] at hlo
    exact Nat.lt_of_lt_of_le hq hlo

theorem log_fuel_upper (fuel n : Nat) (hn : n≤fuel) : n<2^(logFuel fuel n+1) := by
  induction fuel generalizing n with
  | zero =>
    cases hn
    exact Nat.zero_lt_succ 1
  | succ fuel ih =>
    cases hb : Nat.ble 2 n with
    | false =>
      have hn2 : n<2 := by
        apply Nat.lt_of_not_ge
        intro hbad
        have he := Nat.ble_eq_true_of_le hbad
        rw [hb] at he
        cases he
      change n<2^((Nat.ble 2 n).rec 0 ((logFuel fuel (n/2)).succ)+1)
      rw [hb]
      exact hn2
    | true =>
      have hq := half_lt n (Nat.le_of_ble_eq_true hb)
      have hif := ih (n/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq hn))
      change n<2^((Nat.ble 2 n).rec 0 ((logFuel fuel (n/2)).succ)+1)
      rw [hb]
      calc
        n < 2*(n/2+1) := quotient_upper n 2 (by decide)
        _ ≤ 2*2^(logFuel fuel (n/2)+1) := Nat.mul_le_mul_left 2 hif
        _ = 2^((logFuel fuel (n/2)+1)+1) := (Nat.mul_comm 2 _).trans (Nat.pow_succ 2 _).symm

theorem log2_upper (n : Nat) : n<2^(n.log2+1) :=
  log_fuel_upper n n (Nat.le_refl n)

theorem initial_sqrt_guess_upper (n : Nat) :
    n < ((1 <<< (n.log2/2+1))+1)*((1 <<< (n.log2/2+1))+1) := by
  have he : n.log2+1 ≤ (n.log2/2+1)+(n.log2/2+1) := by
    rw [← two_mul]
    exact half_upper _
  have hp := Nat.pow_le_pow_right (by decide : 0<2) he
  have hn : n<2^(n.log2/2+1)*2^(n.log2/2+1) := by
    rw [← pow_add]
    exact Nat.lt_of_lt_of_le (log2_upper n) hp
  rw [one_shiftLeft]
  exact Nat.lt_of_lt_of_le hn (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.logFuel
#print axioms Concise.RoundtripReductionDraft.half_lt
#print axioms Concise.RoundtripReductionDraft.log_fuel_upper
#print axioms Concise.RoundtripReductionDraft.log2_upper
#print axioms Concise.RoundtripReductionDraft.initial_sqrt_guess_upper
