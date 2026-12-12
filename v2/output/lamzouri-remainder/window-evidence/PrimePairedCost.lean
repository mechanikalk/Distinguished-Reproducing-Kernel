import PrimeAKSComparison
import PrimeSearchCost

/-!
# Full-batch comparison including an allowance for preliminary work

This is a count of specified arithmetic operations, without bit weights.
Each candidate through M is charged both order loops, two coprimality
checks, two initial remainders and three complete totient sweeps. The
final bound and shift list are charged two more totient sweeps. Trial
division before the order scan is charged separately through (L−1)². The
base-two screen has a two-product allowance per bit. For each exponent
in the power screen there are L bisections and one terminal comparison,
with an allowance of L multiplications per power. Additions, comparisons,
square roots, list operations and memory traffic are outside this model.
-/

namespace CompactDualSpectrum

def preliminaryBudget (L M : ℕ) : ℕ :=
  2 * L + (L - 1) * (L + 1) * L + (L - 1) ^ 2 +
    M * ((L - 1) ^ 2 + L ^ 2 + 3 * M + 4) + 2 * M

theorem preliminaryBudget_le {L M : ℕ} (hL : 7 ≤ L) (hm : (L - 1) ^ 2 < M) :
    preliminaryBudget L M ≤ 6 * M ^ 2 + 6 * M := by
  have he : L ^ 2 + 1 = (L - 1) ^ 2 + 2 * L := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have h5 : 5 * L ≤ M := by nlinarith [Nat.mul_le_mul_left L hL]
  have h₂ : 2 + (L - 1) * (L + 1) ≤ 2 * M := by
    have hx := Nat.mul_le_mul_right (L + 1) (Nat.sub_le L 1)
    rw [Nat.mul_add L, Nat.mul_one, ← sq] at hx
    omega
  have hpre : 2 * L + (L - 1) * (L + 1) * L + (L - 1) ^ 2 ≤ 3 * L * M := by
    have hh := Nat.mul_le_mul_right L h₂
    have hx := Nat.mul_le_mul_right M (show 1 ≤ L by omega)
    nlinarith
  have hscan := Nat.mul_le_mul_left M
    (show (L - 1) ^ 2 + L ^ 2 + 3 * M + 4 ≤ 5 * M + 2 * L + 4 by omega)
  have hmul := Nat.mul_le_mul_right M h5
  unfold preliminaryBudget
  nlinarith

theorem scan_end_large {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    (aksBits n - 1) ^ 2 < weightScanEnd n := by
  have hD : 1 ≤ (aksBits n - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hr, _, hc, ho⟩ := orderScan_spec hn hD
  exact (threshold_totient hn hr hc ho).trans_le
    ((Nat.totient_le _).trans (weightScanEnd_spec hn hL).1)

/-- Budget for preliminary checks, all trial divisors and all cyclic shifts.
The reference is only the dense Step 5 batch at the least published modulus. -/
theorem paired_budget_lt_half {n : ℕ} (hn : 1 < n) (hL : 15 ≤ aksBits n) :
    letI : NeZero (publishedOrder n) :=
      ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (reference_in_range hn (by omega)).1)⟩
    letI : NeZero (minWeightOrder n) :=
      ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (minWeightOrder_spec hn (by omega)).1)⟩
    2 * (batchCost n (minWeightOrder n) (pairedCheckCount (aksBits n) (minWeightOrder n)) +
      pairedBound n (minWeightOrder n) + preliminaryBudget (aksBits n) (weightScanEnd n)) <
    batchCost n (publishedOrder n) (publishedChecks n (publishedOrder n)) := by
  have h7 : 7 ≤ aksBits n := by omega
  obtain ⟨hr, hc, ho, _⟩ := reference_in_range hn h7
  obtain ⟨hr', _, hc', ho'⟩ := minWeightOrder_spec hn h7
  haveI : NeZero (publishedOrder n) := ⟨by omega⟩
  haveI : NeZero (minWeightOrder n) := ⟨by omega⟩
  have hm := scan_end_large hn h7
  have h := twice_reduced_search_cost_lt_published_aux (k := 6) hr hr' h7 (by omega)
    (threshold_totient hn hr hc ho).le (threshold_totient hn hr' hc' ho').le
    (selected_weight_le_reference hn h7) hm (weightScanEnd_spec hn h7).2.1
  rw [add_assoc _ (6 * weightScanEnd n ^ 2)] at h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (preliminaryBudget_le h7 hm) _)) h

/-- For a prime reference modulus its totient dominates that of every
smaller choice. Larger choices are controlled by the weight comparison. -/
theorem selected_shift_saving_prime_modulus {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n)
    (hp : (publishedOrder n).Prime) :
    3 * pairedCheckCount (aksBits n) (minWeightOrder n) ≤ publishedChecks n (publishedOrder n) := by
  obtain ⟨hr, hc, ho, _⟩ := reference_in_range hn hL
  have hu := (threshold_totient hn hr hc ho).le
  rcases le_or_gt (publishedOrder n) (minWeightOrder n) with h | h
  · exact three_mul_reduced_le_published_of_weight hr h hL hu (selected_weight_le_reference hn hL)
  have hphi : (minWeightOrder n).totient ≤ (publishedOrder n).totient := by
    rw [Nat.totient_prime hp]
    exact (Nat.totient_le _).trans (by omega)
  have hs := Nat.mul_le_mul_left (aksBits n) (Nat.sqrt_le_sqrt hphi)
  apply le_trans _ (three_mul_reduced_le_published hL hu)
  unfold pairedCheckCount
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.preliminaryBudget_le
#print axioms CompactDualSpectrum.scan_end_large
#print axioms CompactDualSpectrum.paired_budget_lt_half
#print axioms CompactDualSpectrum.selected_shift_saving_prime_modulus
