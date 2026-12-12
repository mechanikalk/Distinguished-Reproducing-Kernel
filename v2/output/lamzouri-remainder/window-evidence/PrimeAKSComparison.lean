import PrimePaired
import PrimeVariableCost

/-!
# Comparison with Agrawal, Kayal and Saxena, PRIMES is in P

Step 2 specifies the least coprime r with order above the squared
base-two logarithm. Step 5 tests floor(sqrt(phi(r)) * log₂(n)) shifts.
The real formulas here specify the reference only.
-/

namespace CompactDualSpectrum

noncomputable def publishedThreshold (n : ℕ) := ⌊(Real.logb 2 n) ^ 2⌋₊

noncomputable def publishedOrder (n : ℕ) := orderScan n (publishedThreshold n)

theorem threshold_sandwich {n : ℕ} (hn : 1 < n) :
    (aksBits n - 1) ^ 2 ≤ publishedThreshold n ∧ publishedThreshold n ≤ aksBits n ^ 2 := by
  have hl : Real.logb 2 (n : ℝ) < (aksBits n : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast (show n < 2 ^ aksBits n from Nat.lt_log2_self)
  have hp := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn.le)
  refine ⟨Nat.le_floor (published_order_ge hn), ?_⟩
  have hu : (Real.logb 2 (n : ℝ)) ^ 2 ≤ ((aksBits n ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hp hl.le _
  exact_mod_cast (Nat.floor_le (sq_nonneg (Real.logb 2 (n : ℝ)))).trans hu

theorem publishedThreshold_pos {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    1 ≤ publishedThreshold n :=
  (Nat.one_le_pow _ _ (by omega)).trans (threshold_sandwich hn).1

/-- The order scan realizes the exact reference specification, including minimality. -/
theorem publishedOrder_spec {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    IsLeast {r : ℕ | 1 < r ∧ n.Coprime r ∧
      (Real.logb 2 n) ^ 2 < (orderOf (n : ZMod r) : ℝ)} (publishedOrder n) := by
  have hD := publishedThreshold_pos hn hL
  obtain ⟨hr, _, hc, ho⟩ := orderScan_spec hn hD
  refine ⟨⟨hr, hc, ?_⟩, ?_⟩
  · exact (Nat.floor_lt (sq_nonneg _)).mp ((frequency_order_iff hn hr hc).mpr ho)
  · rintro r ⟨hr', hc', ho'⟩
    exact orderScan_min hn hD hr' hc' ((frequency_order_iff hn hr' hc').mp
      ((Nat.floor_lt (sq_nonneg _)).mpr ho'))

theorem threshold_totient {n r : ℕ} (hn : 1 < n) (hr : 1 < r) (hc : n.Coprime r)
    (ho : ∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ r ∣ n ^ k - 1) :
    (aksBits n - 1) ^ 2 < r.totient :=
  (lt_primePowerOrbit_ncard (p := n) hn hr hc ho).trans_le
    (orbit_le_totient hr (dvd_refl n) hc)

/-- The reference modulus lies inside the comparison interval. -/
theorem reference_in_range {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    1 < publishedOrder n ∧ n.Coprime (publishedOrder n) ∧
    (∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ publishedOrder n ∣ n ^ k - 1) ∧
    publishedOrder n ≤ orderScan n (aksBits n ^ 2) := by
  have hD := publishedThreshold_pos hn hL
  obtain ⟨hl, hu⟩ := threshold_sandwich hn
  obtain ⟨hr, _, hc, ho⟩ := orderScan_spec hn hD
  obtain ⟨hr', _, hc', ho'⟩ := orderScan_spec hn (hD.trans hu)
  exact ⟨hr, hc, fun k hk hb ↦ ho k hk (hb.trans hl),
    orderScan_min hn hD hr' hc' fun k hk hb ↦ ho' k hk (hb.trans hu)⟩

/-- A drop-in replacement at the published modulus, after power exclusion.
The trial bound in pairedStage handles the possible reciprocal collisions. -/
theorem paired_at_published_order {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n)
    (hf : aksPowerFree n = true) :
    letI : NeZero (publishedOrder n) :=
      ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (reference_in_range hn hL).1)⟩
    (pairedStage n (publishedOrder n) = true ↔ n.Prime) ∧
      3 * pairedCheckCount (aksBits n) (publishedOrder n) ≤ publishedChecks n (publishedOrder n) := by
  obtain ⟨hr, hc, ho, _⟩ := reference_in_range hn hL
  haveI : NeZero (publishedOrder n) := ⟨by omega⟩
  exact ⟨pairedStage_iff hn hL hr hc hf ho,
    three_mul_reduced_le_published hL (threshold_totient hn hr hc ho).le⟩

theorem selected_weight_le_reference {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    orderWeight n (minWeightOrder n) ≤ orderWeight n (publishedOrder n) := by
  obtain ⟨hr, hc, ho, hu⟩ := reference_in_range hn hL
  exact minWeightOrder_le hn hL hr hc ho hu

/-- This shift comparison uses the actual chosen modulus on both sides. -/
theorem selected_shift_saving {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    3 * pairedCheckCount (aksBits n) (minWeightOrder n) ≤ publishedChecks n (minWeightOrder n) := by
  obtain ⟨hr, _, hc, ho⟩ := minWeightOrder_spec hn hL
  exact three_mul_reduced_le_published hL (threshold_totient hn hr hc ho).le

/-- Full dense coefficient-product counts at the two independently chosen
moduli. All trial divisors on the reduced side are included. -/
theorem selected_batch_saving {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    letI : NeZero (publishedOrder n) :=
      ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (reference_in_range hn hL).1)⟩
    letI : NeZero (minWeightOrder n) :=
      ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (minWeightOrder_spec hn hL).1)⟩
    2 * (batchCost n (minWeightOrder n) (pairedCheckCount (aksBits n) (minWeightOrder n)) +
      pairedBound n (minWeightOrder n)) <
    batchCost n (publishedOrder n) (publishedChecks n (publishedOrder n)) := by
  obtain ⟨hr, hc, ho, _⟩ := reference_in_range hn hL
  obtain ⟨hr', _, hc', ho'⟩ := minWeightOrder_spec hn hL
  haveI : NeZero (publishedOrder n) := ⟨by omega⟩
  haveI : NeZero (minWeightOrder n) := ⟨by omega⟩
  exact twice_reduced_cost_lt_published_of_weight hr hr' hL (threshold_totient hn hr hc ho).le
    (threshold_totient hn hr' hc' ho').le (selected_weight_le_reference hn hL)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.threshold_sandwich
#print axioms CompactDualSpectrum.publishedOrder_spec
#print axioms CompactDualSpectrum.reference_in_range
#print axioms CompactDualSpectrum.paired_at_published_order
#print axioms CompactDualSpectrum.selected_weight_le_reference
#print axioms CompactDualSpectrum.selected_shift_saving
#print axioms CompactDualSpectrum.selected_batch_saving
