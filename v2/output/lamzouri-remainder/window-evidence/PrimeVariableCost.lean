import PrimeShiftCost

/-!
# Comparing full shift batches at different moduli

The binary powering trace has the same length at every modulus. Thus a
search minimizing the shift count times the square of the modulus also
minimizes the number of coefficient multiplications in a full batch.
The comparison charges the reduced test for the additional trial divisions.
-/

namespace CompactDualSpectrum

/-- At a fixed input, comparing weights suffices to compare full batch costs. -/
theorem batchCost_le_of_weight {n r r' m m' : ℕ} [NeZero r] [NeZero r']
    (hw : m' * r' ^ 2 ≤ m * r ^ 2) :
    batchCost n r' m' ≤ batchCost n r m := by
  rw [batchCost_eq, batchCost_eq, aksConvolutions_eq_modulus n r' r 1 1,
    mul_left_comm m', mul_left_comm m]
  exact Nat.mul_le_mul_left _ hw

/-- If the selected modulus is larger, its lower weight also bounds the
number of shifts independently of the change in convolution size. -/
theorem three_mul_reduced_le_published_of_weight {n r r' : ℕ} (hr : 1 < r)
    (hrr' : r ≤ r') (hL : 7 ≤ aksBits n) (hU : (aksBits n - 1) ^ 2 ≤ r.totient)
    (hw : ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2 ≤
      ((aksBits n * r.totient.sqrt + 2) / 4 + 1) * r ^ 2) :
    3 * ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) ≤ publishedChecks n r := by
  apply le_trans _ (three_mul_reduced_le_published hL hU)
  apply Nat.mul_le_mul_left
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.zero_lt_of_lt hr) 2)
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrr' 2)) hw

/-- With no ordering assumption on r and r', the reduced full batch and
trial divisions up to the larger of r' and the squared shift count together
cost strictly less than half the published full batch whenever the selected
weight is no larger than the reference weight. -/
theorem twice_reduced_cost_lt_published_of_weight {n r r' : ℕ} [NeZero r] [NeZero r']
    (hr : 1 < r) (hr' : 1 < r') (hL : 7 ≤ aksBits n)
    (hU : (aksBits n - 1) ^ 2 ≤ r.totient) (hU' : (aksBits n - 1) ^ 2 ≤ r'.totient)
    (hw : ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2 ≤
      ((aksBits n * r.totient.sqrt + 2) / 4 + 1) * r ^ 2) :
    2 * (batchCost n r' ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) +
      max r' (((aksBits n * r'.totient.sqrt + 2) / 4 + 1) ^ 2)) <
        batchCost n r (publishedChecks n r) := by
  let s := (aksBits n * r.totient.sqrt + 2) / 4 + 1
  let s' := (aksBits n * r'.totient.sqrt + 2) / 4 + 1
  have hn : 1 < n := by
    by_contra hn
    rw [aksBits, Nat.log2_def, if_neg (by omega : ¬ 2 ≤ n)] at hL
    omega
  have hrbig : 2 < r' := by
    have h36 : 6 ^ 2 ≤ r' :=
      (Nat.pow_le_pow_left (by omega : 6 ≤ aksBits n - 1) 2).trans
        (hU'.trans (Nat.totient_le r'))
    omega
  have hunit : 2 * r' < aksConvolutions n r' 1 * r' ^ 2 := by
    calc
      2 * r' < r' * r' := Nat.mul_lt_mul_of_pos_right hrbig (Nat.zero_lt_of_lt hr')
      _ = r' ^ 2 := (sq r').symm
      _ ≤ _ := Nat.le_mul_of_pos_left _ (aksConvolutions_pos hn r' 1)
  have htrial : 2 * max r' (s' ^ 2) < batchCost n r' s' := by
    have hs : s' < r' := reduced_count_lt_modulus hr' hL hU'
    have hspos : 0 < s' := Nat.succ_pos _
    rw [batchCost_eq]
    rcases le_total r' (s' ^ 2) with h | h
    · rw [max_eq_right h, sq s', mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left
        ((Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 2)).trans hunit) hspos
    · rw [max_eq_left h]
      exact lt_of_lt_of_le hunit (Nat.le_mul_of_pos_left _ hspos)
  have hbatch : batchCost n r' s' ≤ batchCost n r s := batchCost_le_of_weight hw
  have hpub : 3 * batchCost n r s ≤ batchCost n r (publishedChecks n r) := by
    have hc := Nat.mul_pos (aksConvolutions_pos hn r 1) (pow_pos (Nat.zero_lt_of_lt hr) 2)
    rw [batchCost_eq, batchCost_eq, ← mul_assoc]
    exact (mul_le_mul_iff_left₀ hc).mpr (three_mul_reduced_le_published hL hU)
  change 2 * (batchCost n r' s' + max r' (s' ^ 2)) < batchCost n r (publishedChecks n r)
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.aksConvolutions_eq_modulus
#print axioms CompactDualSpectrum.batchCost_le_of_weight
#print axioms CompactDualSpectrum.three_mul_reduced_le_published_of_weight
#print axioms CompactDualSpectrum.twice_reduced_cost_lt_published_of_weight
