import PointwiseSqrt

namespace Concise.RoundtripReductionDraft

theorem sub_added_right (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact ih

theorem div_go_congr (y : Nat) (hy : 0 < y) (fuel₁ fuel₂ x : Nat)
    (h₁ : x < fuel₁) (h₂ : x < fuel₂) :
    Nat.div.go y hy fuel₁ x h₁ = Nat.div.go y hy fuel₂ x h₂ := by
  induction fuel₁ generalizing fuel₂ x with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : y ≤ x then Nat.div.go y hy fuel₁ (x-y) _ + 1 else 0) =
        (if h : y ≤ x then Nat.div.go y hy fuel₂ (x-y) _ + 1 else 0)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact congrArg Nat.succ (ih _ _ _ _)
      · rw [dif_neg h, dif_neg h]

theorem div_unroll (x y : Nat) (hy : 0 < y) :
    x / y = if y ≤ x then (x-y)/y+1 else 0 := by
  change Nat.div x y = _
  delta Nat.div
  rw [dif_pos hy]
  change (if h : y ≤ x then Nat.div.go y hy x (x-y) _ + 1 else 0) = _
  by_cases h : y ≤ x
  · rw [dif_pos h, if_pos h]
    change _ = Nat.div (x-y) y + 1
    delta Nat.div
    rw [dif_pos hy]
    exact congrArg Nat.succ (div_go_congr y hy _ _ _ _ _)
  · rw [dif_neg h, if_neg h]

theorem div_small (x y : Nat) (h : x < y) : x / y = 0 := by
  rw [div_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem mod_go_congr (y : Nat) (hy : 0 < y) (fuel₁ fuel₂ x : Nat)
    (h₁ : x < fuel₁) (h₂ : x < fuel₂) :
    Nat.modCore.go y hy fuel₁ x h₁ = Nat.modCore.go y hy fuel₂ x h₂ := by
  induction fuel₁ generalizing fuel₂ x with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : y ≤ x then Nat.modCore.go y hy fuel₁ (x-y) _ else x) =
        (if h : y ≤ x then Nat.modCore.go y hy fuel₂ (x-y) _ else x)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact ih _ _ _ _
      · rw [dif_neg h, dif_neg h]

theorem modcore_unroll (x y : Nat) (hy : 0 < y) :
    Nat.modCore x y = if y ≤ x then Nat.modCore (x-y) y else x := by
  delta Nat.modCore
  rw [dif_pos hy]
  change (if h : y ≤ x then Nat.modCore.go y hy x (x-y) _ else x) = _
  by_cases h : y ≤ x
  · rw [dif_pos h, if_pos h, dif_pos hy]
    exact mod_go_congr y hy _ _ _ _ _
  · rw [dif_neg h, if_neg h]

theorem modcore_small (x y : Nat) (h : x < y) : Nat.modCore x y = x := by
  rw [modcore_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem modcore_eq_mod (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
  cases x with
  | zero => exact modcore_small 0 y hy
  | succ x =>
    change Nat.modCore (x+1) y = if y ≤ x+1 then Nat.modCore (x+1) y else x+1
    by_cases h : y ≤ x+1
    · rw [if_pos h]
    · rw [if_neg h]
      exact modcore_small _ _ (Nat.lt_of_not_ge h)

theorem mod_unroll (x y : Nat) (hy : 0 < y) :
    x % y = if y ≤ x then (x-y)%y else x := by
  rw [← modcore_eq_mod x y hy, modcore_unroll x y hy]
  by_cases h : y ≤ x
  · rw [if_pos h, if_pos h]
    exact modcore_eq_mod _ _ hy
  · rw [if_neg h, if_neg h]

theorem mod_small (x y : Nat) (h : x < y) : x % y = x := by
  rw [mod_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem tagged_div (k n r : Nat) (hk : 0 < k) (hr : r < k) : (k*n+r)/k=n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact div_small r k hr
  | succ n ih =>
    have he : k*(n+1)+r = (k*n+r)+k := Nat.add_right_comm (k*n) k r
    rw [he, div_unroll _ k hk, if_pos (Nat.le_add_left k (k*n+r)), sub_added_right, ih]

theorem tagged_mod (k n r : Nat) (hr : r < k) : (k*n+r)%k=r := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact mod_small r k hr
  | succ n ih =>
    have he : k*(n+1)+r = (k*n+r)+k := Nat.add_right_comm (k*n) k r
    rw [he, mod_unroll _ k (Nat.lt_of_le_of_lt (Nat.zero_le _) hr),
      if_pos (Nat.le_add_left k (k*n+r)), sub_added_right, ih]

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.sub_added_right
#print axioms Concise.RoundtripReductionDraft.div_go_congr
#print axioms Concise.RoundtripReductionDraft.div_unroll
#print axioms Concise.RoundtripReductionDraft.div_small
#print axioms Concise.RoundtripReductionDraft.mod_go_congr
#print axioms Concise.RoundtripReductionDraft.modcore_unroll
#print axioms Concise.RoundtripReductionDraft.modcore_small
#print axioms Concise.RoundtripReductionDraft.modcore_eq_mod
#print axioms Concise.RoundtripReductionDraft.mod_unroll
#print axioms Concise.RoundtripReductionDraft.mod_small
#print axioms Concise.RoundtripReductionDraft.tagged_div
#print axioms Concise.RoundtripReductionDraft.tagged_mod
