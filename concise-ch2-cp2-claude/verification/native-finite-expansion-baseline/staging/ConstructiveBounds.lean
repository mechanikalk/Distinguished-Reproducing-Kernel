import ConstructiveDivision
namespace Concise.RoundtripReductionDraft

theorem add_mul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem pow_add (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, mul_assoc]

theorem le_add_witness {m n : Nat} (h : m ≤ n) : ∃ k, n = m+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,congrArg Nat.succ hk⟩

theorem sub_add_of_le (a b : Nat) (h : b ≤ a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := le_add_witness h
  rw [hk, Nat.add_comm b k, sub_added_right]

theorem division_decomposition (n g : Nat) (hg : 0 < g) : g*(n/g)+n%g=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [div_unroll n g hg, mod_unroll n g hg]
    by_cases hle : g ≤ n
    · rw [if_pos hle, if_pos hle, Nat.mul_succ, Nat.add_right_comm]
      exact (congrArg (fun x => x+g) (ih _ (Nat.sub_lt (Nat.lt_of_lt_of_le hg hle) hg))).trans (sub_add_of_le n g hle)
    · rw [if_neg hle, if_neg hle, Nat.mul_zero, Nat.zero_add]

theorem mul_le_from_div (g n : Nat) (h : g ≤ n/g) : g*g ≤ n := by
  cases g with
  | zero => exact Nat.zero_le n
  | succ g =>
    have he := division_decomposition n (g+1) (Nat.zero_lt_succ g)
    exact he ▸ Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.add_mul
#print axioms Concise.RoundtripReductionDraft.mul_assoc
#print axioms Concise.RoundtripReductionDraft.pow_add
#print axioms Concise.RoundtripReductionDraft.sub_add_of_le
#print axioms Concise.RoundtripReductionDraft.mul_le_from_div

#print axioms Concise.RoundtripReductionDraft.division_decomposition
