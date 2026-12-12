import PrimeVariableCost

/-!
# Arithmetic budget for choosing the cyclic modulus

In addition to the dense coefficient products and the trial divisions,
allow k M² + 6 M units for search and preliminary checks. The comparison
is against the full published Step 5 batch alone. A bound on the work of
a particular search procedure must be established separately.
-/

namespace CompactDualSpectrum

private theorem trial_weight_le {s r : ℕ} (hr : 1 < r) (hs : 0 < s) (hsr : s < r) :
    2 * max r (s ^ 2) ≤ s * r ^ 2 := by
  have hsq : 2 * r ≤ r ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right r hr
  rcases le_total r (s ^ 2) with h | h
  · rw [max_eq_right h, sq s, mul_left_comm]
    exact Nat.mul_le_mul_left s ((Nat.mul_le_mul_left 2 hsr.le).trans hsq)
  · rw [max_eq_left h]
    exact hsq.trans (Nat.le_mul_of_pos_left _ hs)

/-- A general search allowance of k M² + 6 M units, provided the selected
weight covers M² and the input supplies enough squarings per shift. -/
theorem twice_reduced_search_cost_lt_published_aux {n r r' M k : ℕ} [NeZero r] [NeZero r']
    (hr : 1 < r) (hr' : 1 < r') (hL : 7 ≤ aksBits n) (hk : 2 * k + 3 ≤ aksBits n)
    (hU : (aksBits n - 1) ^ 2 ≤ r.totient) (hU' : (aksBits n - 1) ^ 2 ≤ r'.totient)
    (hw : ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2 ≤
      ((aksBits n * r.totient.sqrt + 2) / 4 + 1) * r ^ 2)
    (hM1 : (aksBits n - 1) ^ 2 < M)
    (hM2 : M ^ 2 ≤ ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2) :
    2 * (batchCost n r' ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) +
      max r' (((aksBits n * r'.totient.sqrt + 2) / 4 + 1) ^ 2) + k * M ^ 2 + 6 * M) <
        batchCost n r (publishedChecks n r) := by
  let s := (aksBits n * r.totient.sqrt + 2) / 4 + 1
  let s' := (aksBits n * r'.totient.sqrt + 2) / 4 + 1
  let W := s' * r' ^ 2
  change M ^ 2 ≤ W at hM2
  have htrial : 2 * max r' (s' ^ 2) ≤ W :=
    trial_weight_le hr' (Nat.succ_pos _) (reduced_count_lt_modulus hr' hL hU')
  have hlinear : 12 * M < W := by
    have hlarge : 6 ^ 2 < M :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 6 ≤ aksBits n - 1) 2) hM1
    apply lt_of_lt_of_le _ hM2
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hquad : 2 * (k * M ^ 2) ≤ 2 * k * W := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ hM2
  have hwork : 2 * k * W + 2 * W ≤ batchCost n r' s' := by
    rw [← Nat.add_mul, batchCost_eq, mul_left_comm s']
    apply Nat.mul_le_mul_right
    exact le_trans (by unfold aksBits at hk; omega) (log2_le_aksConvolutions n r' 1)
  have hbatch : batchCost n r' s' ≤ batchCost n r s := batchCost_le_of_weight hw
  have hpub : 3 * batchCost n r s ≤ batchCost n r (publishedChecks n r) := by
    have hc := Nat.mul_pos
      (lt_of_lt_of_le (by unfold aksBits at hL; omega : 0 < n.log2) (log2_le_aksConvolutions n r 1))
      (pow_pos (Nat.zero_lt_of_lt hr) 2)
    rw [batchCost_eq, batchCost_eq, ← mul_assoc]
    exact (mul_le_mul_iff_left₀ hc).mpr (three_mul_reduced_le_published hL hU)
  change 2 * (batchCost n r' s' + max r' (s' ^ 2) + k * M ^ 2 + 6 * M) <
    batchCost n r (publishedChecks n r)
  omega

/-- At least sixteen bits suffice for an allowance of 6 M² + 6 M units. -/
theorem twice_reduced_search_cost_lt_published {n r r' M : ℕ} [NeZero r] [NeZero r']
    (hr : 1 < r) (hr' : 1 < r') (hL : 16 ≤ aksBits n)
    (hU : (aksBits n - 1) ^ 2 ≤ r.totient) (hU' : (aksBits n - 1) ^ 2 ≤ r'.totient)
    (hw : ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2 ≤
      ((aksBits n * r.totient.sqrt + 2) / 4 + 1) * r ^ 2)
    (hM1 : (aksBits n - 1) ^ 2 < M)
    (hM2 : M ^ 2 ≤ ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2) :
    2 * (batchCost n r' ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) +
      max r' (((aksBits n * r'.totient.sqrt + 2) / 4 + 1) ^ 2) + 6 * M ^ 2 + 6 * M) <
        batchCost n r (publishedChecks n r) :=
  twice_reduced_search_cost_lt_published_aux (k := 6) hr hr' (by omega) (by omega)
    hU hU' hw hM1 hM2

/-- At least twelve bits suffice for an allowance of 4 M² + 6 M units. -/
theorem twice_reduced_search_cost_lt_published_four {n r r' M : ℕ} [NeZero r] [NeZero r']
    (hr : 1 < r) (hr' : 1 < r') (hL : 12 ≤ aksBits n)
    (hU : (aksBits n - 1) ^ 2 ≤ r.totient) (hU' : (aksBits n - 1) ^ 2 ≤ r'.totient)
    (hw : ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2 ≤
      ((aksBits n * r.totient.sqrt + 2) / 4 + 1) * r ^ 2)
    (hM1 : (aksBits n - 1) ^ 2 < M)
    (hM2 : M ^ 2 ≤ ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) * r' ^ 2) :
    2 * (batchCost n r' ((aksBits n * r'.totient.sqrt + 2) / 4 + 1) +
      max r' (((aksBits n * r'.totient.sqrt + 2) / 4 + 1) ^ 2) + 4 * M ^ 2 + 6 * M) <
        batchCost n r (publishedChecks n r) :=
  twice_reduced_search_cost_lt_published_aux (k := 4) hr hr' (by omega) (by omega)
    hU hU' hw hM1 hM2

end CompactDualSpectrum

#print axioms CompactDualSpectrum.log2_le_aksConvolutions
#print axioms CompactDualSpectrum.twice_reduced_search_cost_lt_published_aux
#print axioms CompactDualSpectrum.twice_reduced_search_cost_lt_published
#print axioms CompactDualSpectrum.twice_reduced_search_cost_lt_published_four
