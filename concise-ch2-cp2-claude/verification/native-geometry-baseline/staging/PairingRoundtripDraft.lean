import Concise.ConstructiveFormulaDecoder
import Mathlib.Tactic.Ring

/-! Direct arithmetic facts for the unchanged Nat.pair/Nat.unpair implementation.
The Newton-iteration proof follows the invariant structure of pinned Mathlib
Data/Nat/Sqrt.lean, but does not invoke its sqrt-correctness/pair-inversion
lemmas or their classical proof dependencies. No numeric definition changes. -/
namespace Concise.ConstructiveRoundtripDraft

theorem pair_left_le (a b : Nat) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs <;> omega

theorem pair_right_le (a b : Nat) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs
  · have h := Nat.le_mul_self b
    omega
  · omega

theorem arithmetic_amgm (a b : Nat) : 4 * a * b ≤ (a + b) * (a + b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      simpa only [Nat.mul_add, Nat.add_mul, show (4 : Nat) = 1 + 1 + 1 + 1 from rfl,
        Nat.one_mul, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_le_add_iff_left]
        using Nat.add_le_add_right (ih b) 4

theorem quotient_upper (n g : Nat) (hg : 0 < g) : n < g * (n / g + 1) := by
  calc
    n = g * (n / g) + n % g := (Nat.div_add_mod n g).symm
    _ < g * (n / g) + g := Nat.add_lt_add_left (Nat.mod_lt n hg) _
    _ = g * (n / g + 1) := (Nat.mul_succ _ _).symm

theorem newton_upper (n g : Nat) (hg : 0 < g) :
    n < ((g + n / g) / 2 + 1) * ((g + n / g) / 2 + 1) := by
  let m := (g + n / g) / 2
  have hhalf : g + n / g + 1 ≤ 2 * (m + 1) := by dsimp [m]; omega
  have hsum : g * g + n < 2 * g * (m + 1) := by
    calc
      g * g + n < g * g + g * (n / g + 1) := Nat.add_lt_add_left (quotient_upper n g hg) _
      _ = g * (g + n / g + 1) := by ring
      _ ≤ g * (2 * (m + 1)) := Nat.mul_le_mul_left g hhalf
      _ = 2 * g * (m + 1) := by ring
  have hproduct : (4 * (g * g)) * n < (4 * (g * g)) * ((m + 1) * (m + 1)) := by
    calc
      _ ≤ (g * g + n) * (g * g + n) := arithmetic_amgm (g * g) n
      _ < (2 * g * (m + 1)) * (2 * g * (m + 1)) := Nat.mul_self_lt_mul_self hsum
      _ = _ := by ring
  apply Nat.lt_of_not_ge
  intro hbad
  exact Nat.not_le_of_gt hproduct (Nat.mul_le_mul_left _ hbad)

theorem sqrt_iter_lower (n g : Nat) : Nat.sqrt.iter n g * Nat.sqrt.iter n g ≤ n := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [Nat.sqrt.iter]
    split_ifs with hnext
    · exact ih _ hnext
    · have hdiv : g ≤ n / g := by omega
      exact Nat.mul_le_of_le_div _ _ _ hdiv

theorem sqrt_iter_upper (n g : Nat) (hupper : n < (g + 1) * (g + 1)) :
    n < (Nat.sqrt.iter n g + 1) * (Nat.sqrt.iter n g + 1) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [Nat.sqrt.iter]
    split_ifs with hnext
    · have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) hnext
      exact ih _ hnext (newton_upper n g hg)
    · exact hupper

theorem initial_sqrt_guess_upper (n : Nat) :
    n < ((1 <<< (n.log2 / 2 + 1)) + 1) * ((1 <<< (n.log2 / 2 + 1)) + 1) := by
  have he : n.log2 + 1 ≤ (n.log2 / 2 + 1) + (n.log2 / 2 + 1) := by omega
  have hp : 2 ^ (n.log2 + 1) ≤ 2 ^ ((n.log2 / 2 + 1) + (n.log2 / 2 + 1)) :=
    Nat.pow_le_pow_right (by decide) he
  have hn : n < 2 ^ (n.log2 / 2 + 1) * 2 ^ (n.log2 / 2 + 1) := by
    simpa only [Nat.pow_add] using Nat.lt_of_lt_of_le Nat.lt_log2_self hp
  rw [Nat.one_shiftLeft]
  exact Nat.lt_of_lt_of_le hn (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

theorem sqrt_lower (n : Nat) : Nat.sqrt n * Nat.sqrt n ≤ n := by
  rw [Nat.sqrt]
  split_ifs with hn
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · exact sqrt_iter_lower _ _

theorem sqrt_upper (n : Nat) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
  rw [Nat.sqrt]
  split_ifs with hn
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · exact sqrt_iter_upper _ _ (initial_sqrt_guess_upper n)

theorem sqrt_unique (n q : Nat) (hlo : q * q ≤ n) (hhi : n < (q + 1) * (q + 1)) :
    Nat.sqrt n = q := by
  have hsl := sqrt_lower n
  have hsu := sqrt_upper n
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hm := Nat.mul_self_le_mul_self (show q + 1 ≤ Nat.sqrt n by omega)
    omega
  · apply Nat.le_of_not_gt
    intro h
    have hm := Nat.mul_self_le_mul_self (show Nat.sqrt n + 1 ≤ q by omega)
    omega

theorem sqrt_square_band (q a : Nat) (ha : a ≤ q + q) :
    Nat.sqrt (q * q + a) = q := by
  apply sqrt_unique
  · omega
  · have he : (q + 1) * (q + 1) = q * q + q + q + 1 := by ring
    rw [he]
    omega

theorem unpair_pair (a b : Nat) : Nat.unpair (Nat.pair a b) = (a, b) := by
  unfold Nat.pair
  split_ifs with h
  · have hs := sqrt_square_band b a (by omega)
    simp only [Nat.unpair, hs, Nat.add_sub_cancel_left, if_pos h]
  · have hs : Nat.sqrt (a * a + a + b) = a := by
      rw [Nat.add_assoc]
      exact sqrt_square_band a (a + b) (by omega)
    unfold Nat.unpair
    rw [hs]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    rw [if_neg (by omega : ¬ a + b < a)]

end Concise.ConstructiveRoundtripDraft
