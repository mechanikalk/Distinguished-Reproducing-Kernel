import Init.Data.Order.Ord
namespace Concise.NatOrderPureProbe

theorem compareSwap (x y : Nat) : compare x y = (compare y x).swap := by
  change compareOfLessAndEq x y = (compareOfLessAndEq y x).swap
  by_cases hxy : x < y
  · rw [compareOfLessAndEq, if_pos hxy, compareOfLessAndEq,
      if_neg (Nat.lt_asymm hxy), if_neg (Nat.ne_of_gt hxy)]
    rfl
  · by_cases heq : x = y
    · subst y
      rw [compareOfLessAndEq, if_neg (Nat.lt_irrefl x), if_pos rfl]
      rfl
    · have hyx : y < x := (Nat.lt_or_gt_of_ne heq).resolve_left hxy
      rw [compareOfLessAndEq, if_neg hxy, if_neg heq, compareOfLessAndEq, if_pos hyx]
      rfl

theorem compareLE (x y : Nat) (h : (compare x y).isLE) : x ≤ y := by
  change (compareOfLessAndEq x y).isLE = true at h
  unfold compareOfLessAndEq at h
  split at h
  · exact Nat.le_of_lt (by assumption)
  · split at h
    · exact Nat.le_of_eq (by assumption)
    · exact Bool.noConfusion h

theorem leCompare (x y : Nat) (h : x ≤ y) : (compare x y).isLE := by
  change (compareOfLessAndEq x y).isLE = true
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · rw [compareOfLessAndEq, if_pos hlt]
    rfl
  · subst y
    rw [compareOfLessAndEq, if_neg (Nat.lt_irrefl x), if_pos rfl]
    rfl

abbrev transOrd : Std.TransOrd Nat where
  eq_swap {x y} := compareSwap x y
  isLE_trans {x y z} hxy hyz := leCompare x z (Nat.le_trans (compareLE x y hxy) (compareLE y z hyz))

#print axioms compareSwap
#print axioms compareLE
#print axioms leCompare
#print axioms transOrd
end Concise.NatOrderPureProbe
