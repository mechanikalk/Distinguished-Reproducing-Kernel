import PrimePeriodReference

/-!
# Counting shifts with early termination

Run consecutive checks until the first failure or the end of the batch.
The second component counts each check attempted, including a failing one.
For a common starting point and predicate, shortening the batch cannot
increase the number of checks executed.
-/

namespace CompactDualSpectrum

def shiftScan (check : ℕ → Bool) (start : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, 0)
  | m + 1 =>
    if check start then
      let v := shiftScan check (start + 1) m
      (v.1, v.2 + 1)
    else (false, 1)

/-- Accumulate completed checks so large batches use constant stack space. -/
private def shiftScanAux (check : ℕ → Bool) (start completed : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, completed)
  | m + 1 =>
    if check start then shiftScanAux check (start + 1) (completed + 1) m
    else (false, completed + 1)

private theorem shiftScanAux_spec (check : ℕ → Bool) (start completed m : ℕ) :
    shiftScanAux check start completed m =
      ((shiftScan check start m).1, completed + (shiftScan check start m).2) := by
  induction m generalizing start completed with
  | zero => rfl
  | succ m ih =>
    rw [shiftScanAux, shiftScan]
    split
    · rw [ih]
      simp only [Nat.add_right_comm completed 1]
      rfl
    · rfl

private def shiftScanTail (check : ℕ → Bool) (start m : ℕ) : Bool × ℕ :=
  shiftScanAux check start 0 m

@[csimp] theorem shiftScan_eq_tail : shiftScan = shiftScanTail := by
  funext check start m
  rw [shiftScanTail, shiftScanAux_spec, Nat.zero_add]

theorem shiftScan_iff (check : ℕ → Bool) (start m : ℕ) :
    (shiftScan check start m).1 = true ↔
      ∀ a, start ≤ a → a < start + m → check a = true := by
  induction m generalizing start with
  | zero =>
    exact ⟨fun _ _ _ _ => by omega, fun _ => rfl⟩
  | succ m ih =>
    rw [shiftScan]
    split
    · next hs =>
      change (shiftScan check (start + 1) m).1 = true ↔ _
      rw [ih]
      constructor
      · intro h a hlo hhi
        rcases hlo.eq_or_lt with rfl | hl
        · exact hs
        exact h a hl (by omega)
      · exact fun h a hl hu => h a (by omega) (by omega)
    · next hs =>
      exact ⟨fun h => by contradiction, fun h => (hs (h start le_rfl (by omega))).elim⟩

theorem shiftScan_mono (check : ℕ → Bool) (start : ℕ) {m l : ℕ} (h : m ≤ l) :
    (shiftScan check start m).2 ≤ (shiftScan check start l).2 := by
  induction m generalizing start l with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases l with
    | zero => omega
    | succ l =>
      conv_lhs => rw [shiftScan]
      conv_rhs => rw [shiftScan]
      split
      · exact Nat.succ_le_succ (ih (start + 1) (Nat.le_of_succ_le_succ h))
      · exact le_rfl

theorem shiftScan_success (check : ℕ → Bool) (start m : ℕ)
    (h : (shiftScan check start m).1 = true) :
    (shiftScan check start m).2 = m := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    rw [shiftScan] at h ⊢
    split at h <;> rename_i hs
    · rw [if_pos hs]
      exact congrArg Nat.succ (ih (start + 1) h)
    · contradiction

theorem shiftScan_le (check : ℕ → Bool) (start m : ℕ) :
    (shiftScan check start m).2 ≤ m := by
  induction m generalizing start with
  | zero => exact le_rfl
  | succ m ih =>
    rw [shiftScan]
    split
    · exact Nat.succ_le_succ (ih (start + 1))
    · exact Nat.succ_pos _

end CompactDualSpectrum

#print axioms CompactDualSpectrum.shiftScan_eq_tail
#print axioms CompactDualSpectrum.shiftScan_iff
#print axioms CompactDualSpectrum.shiftScan_mono
#print axioms CompactDualSpectrum.shiftScan_success
#print axioms CompactDualSpectrum.shiftScan_le
